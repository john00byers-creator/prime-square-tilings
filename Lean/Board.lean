import Strips
namespace Opposite

theorem split_edges (f : Counts) {p r : Nat} (h : 2*r≤p) :
    total r (fun i => f i + f (p-1-i)) ≤ total p f := by
  have both (k : Nat) (hk : k≤p) :
      total k (fun i => f (p-1-i)) + total (p-k) f = total p f := by
    induction k with
    | zero => simp [total]
    | succ k ih =>
      have w := ih (by omega)
      rw [show p-k=(p-1-k)+1 by omega,step] at w
      rw [step,show p-(k+1)=p-1-k by omega]
      omega
  rw [total_add]
  have := both r (by omega)
  have := prefix_le f (show r≤p-r by omega)
  omega

theorem line {p : Nat} {f g : Counts} (h : ∀ i, i<p → f i + g i=1) :
    total p f + total p g=p := by
  rw [← total_add, total_eq (g:=fun _ => 1) h,total_ones]

theorem first_drop (f : Counts) {M : Nat} (small : f M<3) :
    ∃ r, r≤M ∧ f r<3 ∧ ∀ j, j<r → 3≤f j := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    by_cases early : ∃ j, j<M ∧ f j<3
    · obtain ⟨j,hj,e⟩ := early
      obtain ⟨r,hr,u,v⟩ := ih j hj e
      exact ⟨r,by omega,u,v⟩
    · exact ⟨M,by omega,small,fun j hj => by
        by_cases e : f j<3
        · exact False.elim (early ⟨j,hj,e⟩)
        omega⟩

theorem prime_cop {p c : Nat} (prime : ∀ k, k∣p → k=1 ∨ k=p)
    (cp : 0<c) (small : c<p) : Nat.gcd c p = 1 := by
  have h := Nat.le_of_dvd cp (Nat.gcd_dvd_left c p)
  rcases prime _ (Nat.gcd_dvd_right c p) with h|h <;> omega

theorem flip_bin {f : Counts} (h : Binary f) (n : Nat) : Binary (flip n f) := by
  intro i; unfold flip; split
  · apply h
  · omega

/-- A board partition. T x y counts cells at long index x and short index y.
H and V are four arrays each of multiplicities of short offsets. -/
structure Board (p L M : Nat) where
  T : Grid
  H : Family
  V : Family
  odd : p=2*M+1
  prime : ∀ k, k∣p → k=1 ∨ k=p
  small : L<p
  fit : ∀ i, Fits (L+1) (T i)
  hl : H.legal p L
  vl : V.legal p L
  copies : H.count p + V.count p=p
  majority : V.count p < H.count p
  partition : ∀ i, i<p → ∀ j, j<p → H.strip p L T i j + V.strip p L T j i = 1

namespace Board
variable {p L M : Nat} (B : Board p L M)
def X := cols p B.T
def Y := rows p B.T
def R := flip (L+1) B.Y
def A := B.H.strip p L B.T
def E := B.V.strip p L B.T

theorem column {i : Nat} (hi : i<p) :
    B.H.front p*B.X i + B.H.back p*B.X (p-1-i) + rows p B.E i = p := by
  rw [X,← B.H.along B.hl B.small B.fit]
  exact line (f:=B.A i) (g:=fun j => B.E j i) (B.partition i hi)

theorem row {i : Nat} (hi : i<p) :
    B.V.front p*B.X i + B.V.back p*B.X (p-1-i) + rows p B.A i = p := by
  rw [X,← B.V.along B.vl B.small B.fit]
  exact line (f:=B.E i) (g:=fun j => B.A j i)
    (fun j hj => by rw [Nat.add_comm]; exact B.partition j hj i hi)

theorem diagonal {i : Nat} (hi : i<p) : 0<B.X i+B.X (p-1-i) := by
  by_cases h : 0<B.X i+B.X (p-1-i)
  · exact h
  have a : B.X i=0 := by omega
  have b : B.X (p-1-i)=0 := by omega
  have u := term_le (B.A i) hi
  have v := term_le (B.E i) hi
  change B.A i i ≤ cols p (B.H.strip p L B.T) i at u
  change B.E i i ≤ cols p (B.V.strip p L B.T) i at v
  unfold X at a b
  rw [B.H.along B.hl B.small B.fit,a,b,Nat.mul_zero,Nat.mul_zero] at u
  rw [B.V.along B.vl B.small B.fit,a,b,Nat.mul_zero,Nat.mul_zero] at v
  have z : B.A i i + B.E i i = 1 := B.partition i hi i hi
  omega

theorem center : 0<B.X M := by
  have odd := B.odd
  have t := B.diagonal (i:=M) (by omega)
  rw [show p-1-M=M by omega] at t
  omega

theorem flags : Binary B.V.pos ∧ Binary B.V.neg := by
  apply B.V.marker B.vl B.odd B.small B.fit _ B.center
  intro j hj
  have odd := B.odd
  have := B.partition j hj M (by omega)
  omega

theorem hflags : Binary B.H.pos ∧ Binary B.H.neg := by
  apply B.H.marker B.hl B.odd B.small B.fit _ B.center
  intro j hj
  have odd := B.odd
  have := B.partition M (by omega) j hj
  omega

theorem pair_max {i : Nat} (hi : i<p) : B.X i + B.X (p-1-i) ≤ 3 := by
  have l := B.column hi
  have r := B.column (i:=p-1-i) (by omega)
  rw [show p-1-(p-1-i)=i by omega] at r
  have t := B.copies
  have u := B.majority
  by_cases e : 4 ≤ B.X i + B.X (p-1-i)
  · have h := Nat.mul_le_mul_left (B.H.count p) e
    unfold Family.count at h u t
    simp only [Nat.mul_add,Nat.add_mul] at h
    omega
  omega

theorem drop : ∃ r, r≤M ∧ B.X r + B.X (p-1-r)<3 ∧
    ∀ j, j<r → B.X j + B.X (p-1-j)=3 := by
  have odd := B.odd
  have t := B.pair_max (i:=M) (by omega)
  rw [show p-1-M=M by omega] at t
  obtain ⟨r,hr,h,v⟩ := first_drop (fun i => B.X i + B.X (p-1-i))
    (M:=M) (by dsimp; rw [show p-1-M=M by omega]; omega)
  exact ⟨r,hr,h,fun j hj => Nat.le_antisymm (B.pair_max (by omega)) (v j hj)⟩

theorem edge {i j : Nat} (hi : i<p) (hj : j<p) (h : rows p B.E i=0) :
    1 ≤ B.A i j := by
  have t : B.E j i ≤ rows p B.E i := term_le (fun k => B.E k i) hj
  have z : B.A i j + B.E j i=1 := B.partition i hi j hj
  omega

theorem scans {i : Nat} (hi : i<p) :
    rows p B.E i = scan B.V.pos B.V.neg B.Y B.R i ∧
    rows p B.E (p-1-i) =
    scan (flip (p-L) B.V.neg) (flip (p-L) B.V.pos) B.Y B.R i :=
  ⟨B.V.across _ _ _ _, B.V.opposite B.vl B.fit hi⟩

theorem boundary {F : Family} (ok : F.legal p L) :
    rows p (F.strip p L B.T) 0 = F.pos 0*B.Y 0+F.neg 0*B.Y L ∧
    rows p (F.strip p L B.T) (p-1) =
      F.neg (p-L-1)*B.Y 0 + F.pos (p-L-1)*B.Y L := by
  have t := B.small
  have a := F.across p L B.T 0
  have b := F.opposite ok B.fit (i:=0) (by omega)
  simp only [scan,conv_zero,flip,if_pos (show 0<p-L by omega),
    if_pos (show 0<L+1 by omega),Nat.sub_zero,Nat.add_sub_cancel] at a b
  exact ⟨a,b⟩

end Board
end Opposite
