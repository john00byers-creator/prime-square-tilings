import Board
namespace Opposite

structure Readings (p : Nat) (U W : Counts) (c d : Nat) where
  G : Counts
  H : Counts
  J : Counts
  K : Counts
  Y : Counts
  R : Counts
  bg : Binary G
  bh : Binary H
  bj : Binary J
  bk : Binary K
  start : Y 0=c
  last : R 0=d
  left : ∀ i, i<p → U i=scan G J Y R i
  right : ∀ i, i<p → W i=scan K H Y R i

namespace Readings
variable {p c d : Nat} {U W : Counts}
def swapSides (D : Readings p U W c d) : Readings p W U c d :=
  ⟨D.K,D.J,D.H,D.G,D.Y,D.R,D.bk,D.bj,D.bh,D.bg,D.start,D.last,D.right,D.left⟩

def swapEnds (D : Readings p U W c d) : Readings p U W d c :=
  ⟨D.J,D.K,D.G,D.H,D.R,D.Y,D.bj,D.bk,D.bg,D.bh,D.last,D.start,
    fun i hi => by rw [D.left i hi,scan,Nat.add_comm]; rfl,
    fun i hi => by rw [D.right i hi,scan,Nat.add_comm]; rfl⟩

theorem initial (D : Readings p U W c d) (hp : 0<p)
    (u : U 0=0) (w : W 0=c) (cp : 0<c) (dp : 0<d) (ne : c≠d) :
    D.G 0=0 ∧ D.J 0=0 ∧ D.H 0=0 ∧ D.K 0=1 := by
  have a := D.left 0 hp
  have b := D.right 0 hp
  simp only [scan,conv_zero,D.start,D.last] at a b
  have bit (f : Counts) (hf : Binary f) : f 0=0 ∨ f 0=1 := by have := hf 0; omega
  have z (m n : Nat) (h : 0=m*c+n*d) : m=0 ∧ n=0 := by
    have := Nat.mul_le_mul_left m cp
    have := Nat.mul_le_mul_left n dp
    omega
  obtain ⟨g,j⟩ := z _ _ (u.symm.trans a)
  rcases bit D.H D.bh with h|h <;> rcases bit D.K D.bk with k|k <;>
    simp only [h,k,Nat.zero_mul,Nat.one_mul] at b <;> omega

theorem apply_bound {n r : Nat} {x y top : Counts} (D : Readings p U W c d)
    (hr : r<p) (cp : 0<c) (dp : 0<d) (ne : c≠d)
    (prime : ∀ k, k∣p → k=1 ∨ k=p)
    (cd : (c:Int) ∣ (p:Int)-d) (cn : 3*n=p+c) (mn : 2*p≤5*n) (minor : 2*n<p)
    (u : U 0=0) (w : W 0=c)
    (l : ∀ i, i<p → n*x i+(p-2*n)*y i+U i=p)
    (b : ∀ i, i<p → n*y i+(p-2*n)*x i+W i=p)
    (pair : ∀ i, i<r → x i+y i=3)
    (first : 1≤x r+y r ∧ x r+y r<3)
    (edge : ∀ i, i<r → U i=0 ∨ W i=0 → 1≤top i)
    (cap : total r top≤c) : c≤20 ∧ p≤100 := by
  obtain ⟨g,j,h,k⟩ := D.initial (by omega) u w cp dp ne
  have eq (a b z : Nat) (e : n*a+(p-2*n)*b+z=p) :
      a≤2 ∧ (z:Int)=residual p n a b := by
    constructor
    · by_cases bad : 3≤a
      · have := Nat.mul_le_mul_left n bad; omega
      omega
    · have w := congrArg Int.ofNat e
      change ((n*a+(p-2*n)*b+z : Nat):Int)=(p:Int) at w
      simp only [Int.natCast_add,Int.natCast_mul,show ((p-2*n:Nat):Int)=(p:Int)-2*n by omega] at w
      unfold residual
      omega
  apply bound_from_sides (n:=n) (d:=d) (r:=r)
  exact {
    x:=x, y:=y, top:=top, G:=D.G, H:=D.H, J:=D.J, K:=D.K, Y:=D.Y, R:=D.R
    y0:=D.start, last:=D.last, cd:=cd, cn:=cn, minority:=mn, cp:=cp, dp:=dp
    cop:=prime_cop prime cp (by omega)
    bg:=D.bg, bh:=D.bh, bj:=D.bj, bk:=D.bk, g0:=g, h0:=h, j0:=j, k0:=k
    pair:=fun i hi => ⟨(eq _ _ _ (l i (by omega))).1,(eq _ _ _ (b i (by omega))).1,pair i hi⟩
    first:=first
    left:=fun i hi => by rw [liftN,← D.left i (by omega)]; exact (eq _ _ _ (l i (by omega))).2
    right:=fun i hi => by rw [liftN,← D.right i (by omega)]; exact (eq _ _ _ (b i (by omega))).2
    cover:=fun i hi e => edge i hi (by
      have := (eq _ _ _ (l i (by omega))).2
      have := (eq _ _ _ (b i (by omega))).2
      omega)
    capacity:=cap }
end Readings

namespace Board
variable {p L M : Nat} (B : Board p L M)
def left := rows p B.E
def right (i : Nat) := B.left (p-1-i)
def top := rows p B.A
def readings : Readings p B.left B.right (B.Y 0) (B.Y L) :=
  ⟨B.V.pos,flip (p-L) B.V.pos,B.V.neg,flip (p-L) B.V.neg,B.Y,B.R,
   B.flags.1,flip_bin B.flags.1 _,B.flags.2,flip_bin B.flags.2 _,rfl,
   by simp [R,flip],fun _ hi => (B.scans hi).1,fun _ hi => (B.scans hi).2⟩

theorem equations {a b : Nat} {x y : Counts}
    (aa : a+b=B.H.count p)
    (e : ∀ i, i<p → a*x i+b*y i+B.left i=p)
    (f : ∀ i, i<p → a*y i+b*x i+B.right i=p)
    (x0 : x 0=2) (y0 : y 0=1)
    {c d : Nat} (D : Readings p B.left B.right c d)
    (cp : 0<c) (dp : 0<d) (ne : c≠d)
    (cd : (c:Int) ∣ (p:Int)-d)
    (vw : (B.left 0=0 ∧ B.right 0=c) ∨ (B.left 0=c ∧ B.right 0=0))
    {t : Nat} (ht : t<p) (tc : B.top t=c)
    (mx : B.X t≤2 ∧ B.X (p-1-t)≤2)
    (xy : ∀ i, x i+y i=B.X i+B.X (p-1-i)) :
    c≤20 ∧ p≤100 := by
  have odd := B.odd
  have copies := B.copies
  have majority := B.majority
  have l := e 0 (by omega)
  have w := f 0 (by omega)
  rw [x0,y0,Nat.mul_one] at l w
  have cn : 3*B.V.count p=p+c := by omega
  have minority : 2*p≤5*B.V.count p := by
    have h := B.row ht
    change _ + B.top t = p at h
    have := Nat.mul_le_mul_left (B.V.front p) mx.1
    have := Nat.mul_le_mul_left (B.V.back p) mx.2
    unfold Family.count at cn ⊢
    omega
  obtain ⟨r,hr,first,prev⟩ := B.drop
  have pair (i : Nat) (hi : i<r) : x i+y i=3 := (xy i).trans (prev i hi)
  have low := B.diagonal (i:=r) (by omega)
  have xr := xy r
  let z := fun i => B.A i t+B.A (p-1-i) t
  have cap : total r z≤c := by
    have h := split_edges (fun i => B.A i t) (p:=p) (r:=r) (by omega)
    exact Nat.le_trans h (Nat.le_of_eq tc)
  have edge (i : Nat) (hi : i<r) (h : B.left i=0 ∨ B.right i=0) : 1≤z i := by
    unfold z
    rcases h with h|h
    · have := B.edge (i:=i) (by omega) ht h; omega
    · have := B.edge (i:=p-1-i) (by omega) ht h; omega
  rcases vw with ⟨u,v⟩|⟨u,v⟩
  · have ah : a=B.V.count p := by omega
    have bh : b=p-2*B.V.count p := by omega
    rw [ah,bh] at e f
    exact D.apply_bound (by omega) cp dp ne B.prime cd cn minority (by omega)
      u v e f pair (by omega) edge cap
  · have bh : b=B.V.count p := by omega
    have ah : a=p-2*B.V.count p := by omega
    rw [ah,bh] at e f
    exact D.swapSides.apply_bound (by omega) cp dp ne B.prime cd cn minority (by omega)
      v u (x:=x) (y:=y) (fun i hi => by rw [Nat.add_comm (_*_)]; exact f i hi)
      (fun i hi => by rw [Nat.add_comm (_*_)]; exact e i hi)
      pair (by omega) (fun i hi h => edge i hi h.symm) cap
end Board
end Opposite
