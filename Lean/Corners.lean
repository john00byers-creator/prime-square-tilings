import Symmetry
namespace Opposite

structure Mask where
  a : Nat
  b : Nat
  ha : a≤1
  hb : b≤1
namespace Mask
def pay (m : Mask) (c d : Nat) := m.a*c + m.b*d
def rev (m : Mask) : Mask := ⟨m.b,m.a,m.hb,m.ha⟩
theorem turn (m : Mask) (c d : Nat) : m.rev.pay d c = m.pay c d := Nat.add_comm _ _
end Mask

namespace Family
def near (F : Family) (h : Binary F.pos ∧ Binary F.neg) : Mask :=
  ⟨F.pos 0,F.neg 0,h.1 _,h.2 _⟩
def far (F : Family) (s : Nat) (h : Binary F.pos ∧ Binary F.neg) : Mask :=
  ⟨F.neg s,F.pos s,h.2 _,h.1 _⟩

theorem hit {p L : Nat} {f g : Counts} (hf : Fits (p-L) f)
    (hg : Fits (L+1) g) (small : L<p) :
    conv f g (p-1) = f (p-L-1)*g L := by
  have t := reflect_conv hf hg (i:=0) (by omega)
  simpa [conv_zero,flip,show 0<p-L by omega] using t

theorem corners {p L : Nat} {T : Grid} {F : Family}
    (ok : F.legal p L) (fit : ∀ i, Fits (L+1) (T i)) (small : L<p)
    (h : Binary F.pos ∧ Binary F.neg) :
    let u := T 0 0 + T (p-1) 0
    let v := T 0 L + T (p-1) L
    let S := F.strip p L T
    S 0 0 + S (p-1) 0 = (F.near h).pay u v ∧
    S 0 (p-1) + S (p-1) (p-1) = (F.far (p-L-1) h).pay u v := by
  obtain ⟨a,b,c,d⟩ := ok
  have aux (i : Nat) : flip (L+1) (T i) L = T i 0 := by simp [flip]
  have aux' (i : Nat) : flip (L+1) (T i) 0 = T i L := by simp [flip]
  dsimp only
  unfold strip near far Mask.pay
  simp only [Nat.sub_zero,Nat.sub_self,conv_zero,hit a (fit _) small,
    hit b (flip_fits _ _) small,hit c (fit _) small,hit d (flip_fits _ _) small,
    aux,aux',pos,neg,Nat.add_mul,Nat.mul_add]
  omega
end Family

structure Edges (p c d : Nat) where
  l : Mask
  r : Mask
  t : Mask
  b : Mask
  u : Nat
  v : Nat
  sum : l.pay c d + r.pay c d + t.pay c d + b.pay c d=p
  positive : 0<t.pay c d ∧ 0<b.pay c d
  unequal : c≠d → l.pay c d≠r.pay c d ∧ t.pay c d≠b.pay c d
  four : l.pay u v + r.pay u v + t.pay u v + b.pay u v=4
  meet : (0<l.pay u v ∧ 0<r.pay u v) ∨ (0<t.pay u v ∧ 0<b.pay u v)

namespace Board
variable {p L M : Nat} (B : Board p L M)
def west := B.V.near B.flags
def east := B.V.far (p-L-1) B.flags
def north := B.H.near B.hflags
def south := B.H.far (p-L-1) B.hflags

theorem extreme :
    B.west.pay (B.Y 0) (B.Y L)=B.left 0 ∧ B.east.pay (B.Y 0) (B.Y L)=B.right 0 ∧
    B.north.pay (B.Y 0) (B.Y L)=B.top 0 ∧ B.south.pay (B.Y 0) (B.Y L)=B.top (p-1) :=
  ⟨(B.boundary B.vl).1.symm,(B.boundary B.vl).2.symm,
    (B.boundary B.hl).1.symm,(B.boundary B.hl).2.symm⟩

def edges (cy : 0<B.Y 0) (dr : 0<B.Y L)
    (ends : (B.X 0=2 ∧ B.X (p-1)=1) ∨ (B.X 0=1 ∧ B.X (p-1)=2)) :
    Edges p (B.Y 0) (B.Y L) := by
  have odd := B.odd
  have hp : 0<p := by omega
  have hs : p-1<p := by omega
  have a := B.column hp
  have b := B.column hs
  have c := B.row hp
  have d := B.row hs
  simp only [Nat.sub_zero,Nat.sub_self] at a b c d
  have cp := B.copies
  have mj := B.majority
  unfold Family.count at cp mj
  have e := B.extreme.1
  have f := B.extreme.2.1
  have g := B.extreme.2.2.1
  have k := B.extreme.2.2.2
  simp only [right,left,top] at e f g k
  simp only [Nat.sub_zero] at f
  have x := Family.corners B.vl B.fit B.small B.flags
  have y := Family.corners B.hl B.fit B.small B.hflags
  have nw := B.partition 0 hp 0 hp
  have ne := B.partition (p-1) hs 0 hp
  have sw := B.partition 0 hp (p-1) hs
  have se := B.partition (p-1) hs (p-1) hs
  refine ⟨B.west,B.east,B.north,B.south,B.T 0 0+B.T (p-1) 0,B.T 0 L+B.T (p-1) L,
      ?_,?_,?_,?_,?_⟩
  · rcases ends with ⟨i,j⟩|⟨i,j⟩ <;> rw [i,j] at a b c d <;> omega
  · rcases ends with ⟨i,j⟩|⟨i,j⟩ <;> rw [i,j] at c d <;> omega
  · intro diff
    have := B.asymmetry cy dr diff
    rcases ends with ⟨i,j⟩|⟨i,j⟩ <;> rw [i,j] at a b c d <;> omega
  · unfold west east north south
    dsimp only at x y
    omega
  · unfold west east north south
    dsimp only at x y
    omega
end Board
end Opposite
