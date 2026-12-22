import Cutoff
namespace Opposite

theorem scan_unique {f g h k Y R : Counts} {p : Nat}
    (bf : Binary f) (bg : Binary g) (bh : Binary h) (bk : Binary k)
    (cy : 0<Y 0) (dr : 0<R 0) (diff : Y 0≠R 0)
    (e : ∀ i, i<p → scan f g Y R i = scan h k Y R i) :
    ∀ i, i<p → f i=h i ∧ g i=k i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have eq := e i hi
    have a := total_eq (n:=i) (f:=fun j => f j*Y (i-j)) (g:=fun j => h j*Y (i-j))
      (fun j hj => by dsimp; rw [(ih j hj (by omega)).1])
    have b := total_eq (n:=i) (f:=fun j => g j*R (i-j)) (g:=fun j => k j*R (i-j))
      (fun j hj => by dsimp; rw [(ih j hj (by omega)).2])
    simp only [scan,conv,step,a,b,Nat.sub_self] at eq
    have bit (x : Counts) (bx : Binary x) : x i=0 ∨ x i=1 := by have := bx i; omega
    rcases bit f bf with u|u <;> rcases bit g bg with v|v <;>
      rcases bit h bh with w|w <;> rcases bit k bk with z|z <;>
      simp only [u,v,w,z,Nat.zero_mul,Nat.one_mul] at eq <;> omega

namespace Family
theorem parity {p L : Nat} {T : Grid} {F : Family}
    (ok : F.legal p L) (fit : ∀ i, Fits (L+1) (T i))
    (bf : Binary F.pos) (bg : Binary F.neg)
    (cy : 0<rows p T 0) (dr : 0<rows p T L) (diff : rows p T 0≠rows p T L)
    (same : ∀ i, i<p → rows p (F.strip p L T) i = rows p (F.strip p L T) (p-1-i)) :
    F.count p = 2 * total p F.pos := by
  have e (i : Nat) (hi : i<p) := (F.across p L T i).symm.trans ((same i hi).trans
    (F.opposite ok fit hi))
  have aux : flip (L+1) (rows p T) 0=rows p T L := by simp [flip]
  have u := scan_unique bf bg (flip_bin bg _) (flip_bin bf _) cy
    (by rw [aux]; exact dr) (by rw [aux]; exact diff) e
  have a : total p F.pos = total p (flip (p-L) F.neg) := total_eq fun i hi => (u i hi).1
  obtain ⟨_,v,_,w⟩ := ok
  have ft : Fits (p-L) F.neg := fun i hi => by simp [neg,v i hi,w i hi]
  rw [sum_flip ft (by omega)] at a
  unfold pos neg at a
  rw [total_add,total_add] at a
  unfold count front back pos
  rw [total_add]
  omega
end Family

namespace Board
variable {p L M : Nat} (B : Board p L M)

theorem asymmetry (cy : 0<B.Y 0) (dr : 0<B.Y L) (diff : B.Y 0≠B.Y L) :
    B.H.front p ≠ B.H.back p ∧ B.V.front p ≠ B.V.back p := by
  have cp := B.copies
  have odd := B.odd
  unfold Family.count at cp
  constructor
  · intro he
    have u := Family.parity B.vl B.fit B.flags.1 B.flags.2 cy dr diff (by
      intro i hi
      have a := B.column hi
      have b := B.column (i:=p-1-i) (by omega)
      rw [show p-1-(p-1-i)=i by omega] at b
      rw [he] at a b
      change rows p B.E i=rows p B.E (p-1-i)
      omega)
    unfold Family.count at u; omega
  · intro he
    have u := Family.parity B.hl B.fit B.hflags.1 B.hflags.2 cy dr diff (by
      intro i hi
      have a := B.row hi
      have b := B.row (i:=p-1-i) (by omega)
      rw [show p-1-(p-1-i)=i by omega] at b
      rw [he] at a b
      change rows p B.A i=rows p B.A (p-1-i)
      omega)
    unfold Family.count at u; omega
end Board
end Opposite
