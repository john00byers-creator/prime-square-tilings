import Bridge
namespace Opposite
abbrev Grid := Nat → Counts

def flip (n : Nat) (f : Counts) (i : Nat) := if i<n then f (n-1-i) else 0
def Fits (n : Nat) (f : Counts) : Prop := ∀ i, n≤i → f i = 0

theorem flip_fits (n : Nat) (f : Counts) : Fits n (flip n f) := by
  intro i hi; simp [flip, Nat.not_lt.mpr hi]

theorem shorten {n m : Nat} {f : Counts} (h : Fits n f) (hm : n≤m) :
    total m f = total n f := by
  induction m with
  | zero => simp [show n=0 by omega]
  | succ m ih =>
    by_cases e : n=m+1
    · rw [e]
    rw [step,h m (by omega),Nat.add_zero,ih (by omega)]

theorem sum_flip {n m : Nat} {f : Counts} (h : Fits n f) (hm : n≤m) :
    total m (flip n f) = total m f := by
  rw [shorten (flip_fits _ _) hm,shorten h hm,← total_rev n f]
  exact total_eq fun i hi => by simp [flip,hi]

theorem mass {p L : Nat} {f g : Counts} (hf : Fits (p-L) f) (hg : Fits (L+1) g) :
    total p (conv f g) = total p f * total p g := by
  rw [triangle,← total_mul]
  apply total_eq
  intro i _
  by_cases h : p-L≤i
  · simp [hf i h]
  rw [shorten hg (show L+1≤p-i by omega),shorten hg (show L+1≤p by omega)]

theorem padded {f : Counts} (g : Counts) {n : Nat} (hf : Fits n f) (i : Nat) :
    conv f g i = total n (fun j => if j≤i then f j*g (i-j) else 0) := by
  let u := fun j => if j≤i then f j*g (i-j) else 0
  have a : Fits (i+1) u := fun j hj => if_neg (by omega)
  have b : Fits n u := fun j hj => by simp [u,hf j hj]
  calc
    _ = total (i+1) u := total_eq fun j hj => by simp [u,show j≤i by omega]
    _ = total (n+i+1) u := (shorten a (by omega)).symm
    _ = _ := shorten b (by omega)

/-- Reflected offsets have length p-L. Tile slices have length L+1. -/
theorem reflect_conv {p L : Nat} {f g : Counts} (hf : Fits (p-L) f) (hg : Fits (L+1) g)
    {i : Nat} (hi : i<p) :
    conv f g (p-1-i) = conv (flip (p-L) f) (flip (L+1) g) i := by
  rw [padded _ hf,padded _ (flip_fits _ _),← total_rev (p-L) (fun j =>
    if j≤p-1-i then f j*g (p-1-i-j) else 0)]
  apply total_eq
  intro j hj
  simp only [flip,if_pos hj]
  by_cases a : j≤i
  · rw [if_pos a]
    by_cases b : i-j<L+1
    · rw [if_pos b,if_pos (by omega),show p-1-i-(p-L-1-j) = L+1-1-(i-j) by omega]
    · rw [if_neg b,if_neg (by omega),Nat.mul_zero]
  · rw [if_neg a,if_pos (by omega),hg _ (by omega),Nat.mul_zero]

theorem swap (n m : Nat) (f : Grid) :
    total n (fun i => total m (f i)) = total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero =>
    induction m with
    | zero => rfl
    | succ m ih => rw [step m]; exact (show 0=total m (fun j => total 0 (fun i => f i j)) from ih)
  | succ n ih => rw [step,ih,← total_add]; rfl

def rows (p : Nat) (T : Grid) (j : Nat) := total p (fun i => T i j)
def cols (p : Nat) (T : Grid) (i : Nat) := total p (T i)

theorem sum_conv (p : Nat) (f : Counts) (T : Grid) (j : Nat) :
    total p (fun i => conv f (T i) j) = conv f (rows p T) j := by
  unfold conv
  rw [swap p (j+1) (fun i k => f k * T i (j-k))]
  apply total_eq
  intro k _
  simp only [rows, Nat.mul_comm (f k),total_mul]

theorem rows_flip (p n : Nat) (T : Grid) :
    rows p (fun i => flip n (T i)) = flip n (rows p T) := by
  funext j
  by_cases h : j<n
  · simp [flip, rows, h]
  · have z : total p (fun _ => 0) = 0 := by
      induction p with
      | zero => rfl
      | succ p ih => rw [step, ih]
    simp [flip,rows,h,z]

theorem conv_add (f g h : Counts) (i : Nat) :
    conv (fun j => f j + g j) h i = conv f h i + conv g h i := by
  simp only [conv,Nat.add_mul,total_add]

theorem conv_zero (f g : Counts) : conv f g 0 = f 0 * g 0 := by simp [conv,total]

structure Family where
  ff : Counts
  fr : Counts
  rf : Counts
  rr : Counts

namespace Family
variable (F : Family)
def pos (j : Nat) := F.ff j + F.rf j
def neg (j : Nat) := F.fr j + F.rr j
def front (p : Nat) := total p F.ff + total p F.fr
def back (p : Nat) := total p F.rf + total p F.rr
def count (p : Nat) := F.front p + F.back p
def legal (p L : Nat) := Fits (p-L) F.ff ∧ Fits (p-L) F.fr ∧
    Fits (p-L) F.rf ∧ Fits (p-L) F.rr

/-- First letter for the long axis, second letter for the short axis. -/
def strip (p L : Nat) (T : Grid) (i j : Nat) :=
  conv F.ff (T i) j + conv F.fr (flip (L+1) (T i)) j +
  (conv F.rf (T (p-1-i)) j + conv F.rr (flip (L+1) (T (p-1-i))) j)

theorem across (p L : Nat) (T : Grid) (j : Nat) :
    rows p (F.strip p L T) j = scan F.pos F.neg (rows p T) (flip (L+1) (rows p T)) j := by
  unfold rows strip scan pos neg
  rw [total_add,total_add,total_add,
    total_rev p (fun i => conv F.rf (T i) j),
    total_rev p (fun i => conv F.rr (flip (L+1) (T i)) j),
    sum_conv,sum_conv p F.fr (fun i => flip (L+1) (T i)),
    sum_conv,sum_conv p F.rr (fun i => flip (L+1) (T i)), rows_flip,conv_add,conv_add]
  unfold rows; omega

theorem along {p L : Nat} {T : Grid} (ok : F.legal p L) (small : L<p)
    (fit : ∀ i, Fits (L+1) (T i)) (i : Nat) :
    cols p (F.strip p L T) i = F.front p*cols p T i + F.back p*cols p T (p-1-i) := by
  obtain ⟨a,b,c,d⟩ := ok
  unfold cols strip front back
  rw [total_add,total_add,total_add,mass a (fit i),mass b (flip_fits _ _),
    mass c (fit _),mass d (flip_fits _ _),sum_flip (fit i) small,sum_flip (fit _) small,
    Nat.add_mul,Nat.add_mul]

theorem opposite {p L : Nat} {T : Grid} (ok : F.legal p L)
    (fit : ∀ i, Fits (L+1) (T i)) {i : Nat} (hi : i<p) :
    rows p (F.strip p L T) (p-1-i) =
      scan (flip (p-L) F.neg) (flip (p-L) F.pos) (rows p T) (flip (L+1) (rows p T)) i := by
  obtain ⟨a,b,c,d⟩ := ok
  have u : Fits (p-L) F.pos := fun j hj => by simp [pos,a j hj,c j hj]
  have v : Fits (p-L) F.neg := fun j hj => by simp [neg,b j hj,d j hj]
  have w : Fits (L+1) (rows p T) := by
    intro k hk
    unfold rows
    have z : total p (fun _ => 0) = 0 := by
      clear hi a b c d u v
      induction p with
      | zero => rfl
      | succ p ih => rw [step]; simp [total] at *; exact ih
    rw [← z]
    exact total_eq fun j _ => fit j k hk
  have e : flip (L+1) (flip (L+1) (rows p T)) = rows p T := by
    funext j
    by_cases h : j<L+1
    · simp [flip,h,show L+1-1-j<L+1 by omega,show L-(L-j)=j by omega,show L-j<L+1 by omega]
    · simp [flip,h,w j (by omega)]
  rw [across,scan,reflect_conv u w hi,reflect_conv v (flip_fits _ _) hi,e,Nat.add_comm]
  rfl

theorem marker {p L M : Nat} {T : Grid} (ok : F.legal p L)
    (odd : p=2*M+1) (small : L<p) (fit : ∀ i, Fits (L+1) (T i))
    (one : ∀ j, j<p → F.strip p L T M j ≤ 1) (mid : 0<cols p T M) :
    Binary F.pos ∧ Binary F.neg := by
  have markerAux (f g : Counts) (hf : Fits (p-L) f) (hg : Fits (L+1) g)
      (posG : 0<total p g) (bound : ∀ j, j<p → conv f g j ≤ 1) : Binary f := by
    intro i
    by_cases h : p-L≤i
    · simp [hf i h]
    by_cases bad : f i > 1
    · have zero : ∀ y, y<p → g y = 0 := by
        intro y _
        by_cases hy : L+1≤y
        · exact hg y hy
        have t := term_le (fun k => f k*g (i+y-k)) (show i<i+y+1 by omega)
        have w := Nat.le_trans t (bound (i+y) (by omega))
        simp only [Nat.add_sub_cancel_left] at w
        have := Nat.mul_le_mul_right (g y) bad
        omega
      have e : total p g=0 := by
        suffices ∀ n, n≤p → total n g=0 from this p (by omega)
        intro n
        induction n with
        | zero => intro; rfl
        | succ n ih => intro hn; rw [step,ih (by omega),zero n (by omega)]
      omega
    omega
  obtain ⟨a,b,c,d⟩ := ok
  have both (j : Nat) (hj : j<p) :
      conv F.pos (T M) j + conv F.neg (flip (L+1) (T M)) j ≤ 1 := by
    have h := one j hj
    unfold strip at h
    rw [show p-1-M=M by omega] at h
    unfold pos neg
    rw [conv_add,conv_add]
    omega
  constructor
  · exact markerAux F.pos (T M) (fun j hj => by simp [pos,a j hj,c j hj])
      (fit M) mid (fun j hj => by have := both j hj; omega)
  · exact markerAux F.neg (flip (L+1) (T M)) (fun j hj => by simp [neg,b j hj,d j hj])
      (flip_fits _ _) (by rw [sum_flip (fit M) small]; exact mid)
      (fun j hj => by have := both j hj; omega)

end Family
end Opposite
