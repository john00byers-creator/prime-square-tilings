import Std

/-!
A partial formalization of Opposite Columns in Full-Width Tilings, §§4–5.
All counts are natural numbers. Each start list is given as a function
of depth, and the finite prefix of length n has indices 0,...,n-1.
-/
namespace Opposite

def total (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | i+1 => total i f + f i

theorem step (n : Nat) (f : Nat → Nat) : total (n+1) f = total n f + f n := rfl

theorem total_mono {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem total_eq {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    total n f = total n g :=
  Nat.le_antisymm (total_mono fun i hi => Nat.le_of_eq (h i hi))
    (total_mono fun i hi => Nat.le_of_eq (h i hi).symm)

theorem total_add (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem total_mul (n : Nat) (f : Nat → Nat) (b : Nat) :
    total n (fun i => f i * b) = total n f * b := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih, Nat.add_mul]

theorem total_ones (n : Nat) : total n (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]

theorem total_shift (n : Nat) (f : Nat → Nat) :
    total (n+1) f = f 0 + total n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, step n]; omega

theorem total_rev (n : Nat) (f : Nat → Nat) :
    total n (fun i => f (n-1-i)) = total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total_shift, step n f]
    have hh : total n (fun i => f (n+1-1-(i+1))) = total n f := by
      rw [← ih]; apply total_eq; intro i _; congr 1; omega
    rw [hh]; simp [Nat.add_comm]

def conv (f g : Nat → Nat) (r : Nat) := total (r+1) (fun i => f i * g (r-i))

theorem conv_swap (f g : Nat → Nat) (r : Nat) : conv f g r = conv g f r := by
  unfold conv
  rw [← total_rev (r+1) (fun i => g i * f (r-i))]
  apply total_eq
  intro i hi
  simp only [Nat.add_sub_cancel, show r-(r-i)=i by omega, Nat.mul_comm]

theorem triangle (n : Nat) (f g : Nat → Nat) :
    total n (conv f g) = total n (fun i => f i * total (n-i) g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step n (conv f g), ih, conv]
    have add := total_add (n+1) (fun i => f i * total (n-i) g) (fun i => f i * g (n-i))
    have h : total (n+1) (fun i => f i * total (n-i) g) =
        total n (fun i => f i * total (n-i) g) := by rw [total]; simp [total]
    rw [h] at add
    rw [← add]
    apply total_eq
    intro i hi
    rw [← Nat.mul_add, show n+1-i = (n-i)+1 by omega, total]

theorem prefix_le (f : Nat → Nat) {m n : Nat} (h : m ≤ n) : total m f ≤ total n f := by
  induction n with
  | zero => subst_vars; simp [show m=0 by omega]
  | succ n ih =>
    by_cases e : m = n+1
    · simp [e]
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem rectangle (n : Nat) (f g : Nat → Nat) :
    total n (conv f g) ≤ total n f * total n g := by
  rw [triangle, ← total_mul]
  exact total_mono fun i _ => Nat.mul_le_mul_left _ (prefix_le g (by omega))


def Binary (f : Nat → Nat) := ∀ i, f i ≤ 1

theorem diagonal_le {f g : Nat → Nat} (hg : Binary g) (r : Nat) :
    conv f g r ≤ total (r+1) f :=
  total_mono fun i _ => by
    have := Nat.mul_le_mul_left (f i) (hg (r-i))
    simpa using this

-- Twice the number of strict pairs in a binary list is N²-N.
theorem strict_pairs (d : Nat → Nat) (hd : Binary d) (n : Nat) :
    total n d * total n d =
      total n d + 2 * total n (fun i => d i * total i d) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h : d n = 0 ∨ d n = 1 := by have := hd n; omega
    rcases h with h|h <;> simp only [step, h, Nat.add_mul, Nat.mul_add,
      Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero] <;> omega

-- Crossing two matches at r makes a match at an earlier depth.
theorem crossed {f g : Nat → Nat} (hf : Binary f) (hg : Binary g) (r : Nat) :
    conv f g r * conv f g r ≤ conv f g r + 2 * total r (conv f g) := by
  let d := fun i => g i * f (r-i)
  have dg (i : Nat) : d i ≤ g i := by
    simpa [d] using Nat.mul_le_mul_left (g i) (hf (r-i))
  have db : Binary d := fun i => Nat.le_trans (dg i) (hg i)
  have count : conv f g r = total (r+1) d := conv_swap f g r
  rw [count, strict_pairs d db, triangle]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  have ext : total r (fun i => f i * total (r-i) g) =
      total (r+1) (fun i => f i * total (r-i) g) := by rw [step]; simp [total]
  rw [ext, ← total_rev (r+1) (fun i => f i * total (r-i) g)]
  apply total_mono
  intro i hi
  simp only [Nat.add_sub_cancel, show r-(r-i)=i by omega]
  apply Nat.mul_le_mul
  · simpa [d] using Nat.mul_le_mul_right (f (r-i)) (hg i)
  · exact total_mono fun j _ => dg j

theorem four_prod (u v : Nat) : 4*(u*v) ≤ (u+v)*(u+v) := by
  have aux (x y : Nat) (h : x ≤ y) : 4*(x*y) ≤ (x+y)*(x+y) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm t x]
    omega
  rcases Nat.le_total u v with h|h
  · exact aux u v h
  · rw [Nat.mul_comm u v, Nat.add_comm u v]; exact aux v u h

-- Taking k to be the excess rather than the entire winning count is safe.
theorem excess_bound (k a u v b : Nat) (win : a*a ≤ a + 2*(u*v))
    (excess : a = k+b) :
    2*(k*k) ≤ 2*k + (u+v)*(u+v) := by
  have sq : b ≤ b*b := by
    by_cases hb : b=0
    · simp [hb]
    · simpa using Nat.mul_le_mul_left b (show 1 ≤ b by omega)
  rw [excess] at win
  simp only [Nat.add_mul, Nat.mul_add] at win
  have := four_prod u v
  omega

-- If f,g win, the previous coefficients of u,v must pay for all crossings.
theorem budget {f g u v : Nat → Nat} {r k : Nat}
    (hf : Binary f) (hg : Binary g)
    (early : ∀ i, i < r → conv f g i = conv u v i)
    (jump : conv f g r = k + conv u v r) :
    2*(k*k) ≤ 2*k + (total r u + total r v)*(total r u + total r v) := by
  have h := crossed hf hg r
  rw [total_eq early] at h
  have lim := rectangle r u v
  exact excess_bound k _ _ _ _ (by omega : conv f g r * conv f g r ≤
    conv f g r + 2*(total r u * total r v)) jump

theorem slots {f g u v : Nat → Nat} {r : Nat}
    (exclusive : ∀ i, i < r → f i + g i + u i + v i ≤ 1) :
    total r f + total r g + total r u + total r v ≤ r := by
  have h := total_mono (f:=fun i => f i + g i + u i + v i) (g:=fun _ => 1)
    (n:=r) exclusive
  simpa only [total_add,total_ones] using h

-- The endpoint may carry both J flags. If both occur, at depth zero
-- only one of them can supply a partner. Delete the unused flag.
theorem no_zero_partner (f g : Nat → Nat) (r : Nat) (h : f 0 = 0) (hf : Binary f) :
    conv f g r ≤ total r g := by
  rw [conv_swap, conv, step]
  simp only [Nat.sub_self,h,Nat.mul_zero,Nat.add_zero]
  apply total_mono
  intro i _
  simpa using Nat.mul_le_mul_left (g i) (hf (r-i))

theorem winner_size {f g u v : Nat → Nat} {r : Nat}
    (hf : Binary f) (hg : Binary g) (h0 : f 0 = 0)
    (exclusive : ∀ i, i < r → f i + g i + u i + v i ≤ 1) :
    2 * conv f g r + (total r u + total r v) ≤ r + f r := by
  have first := diagonal_le (f:=f) hg r
  rw [step] at first
  have second := no_zero_partner f g r h0 hf
  have := slots exclusive
  omega

theorem negative_size {f g u v : Nat → Nat} {r : Nat}
    (hf : Binary f) (hg : Binary g) (h0 : f 0 = 0) (h1 : g 0 = 0)
    (exclusive : ∀ i, i < r → f i + g i + u i + v i ≤ 1) :
    2 * conv f g r + (total r u + total r v) ≤ r := by
  have first := no_zero_partner g f r h1 hg
  rw [conv_swap] at first
  have second := no_zero_partner f g r h0 hf
  have := slots exclusive
  omega

theorem positive_limit {k w c : Nat} (res : c+1 ≤ 3*k)
    (space : 2*k+w ≤ c+1) (cross : 2*(k*k) ≤ 2*k+w*w) : c ≤ 5 := by
  have le : w ≤ k := by omega
  have sq := Nat.mul_le_mul le le
  by_cases hk : k ≤ 2
  · omega
  · have h := Nat.mul_le_mul_right k (show 3 ≤ k by omega)
    omega

theorem negative_limit {k w c : Nat} (res : c ≤ 3*k+2)
    (space : 2*k+w ≤ c) (cross : 2*(k*k) ≤ 2*k+w*w) : c ≤ 20 := by
  have le : w ≤ k+2 := by omega
  have sq := Nat.mul_le_mul le le
  simp only [Nat.add_mul, Nat.mul_add] at sq
  by_cases hk : k ≤ 6
  · omega
  · have h := Nat.mul_le_mul_right k (show 7 ≤ k by omega)
    omega

theorem cancel_prime {p c : Nat} (cop : Nat.gcd c p = 1) (x : Int)
    (h : (c : Int) ∣ (p : Int)*x) : (c : Int) ∣ x := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul] at h
  change c ∣ p*x.natAbs at h
  rw [
    ← Nat.dvd_gcd_mul_iff_dvd_mul, cop, Nat.one_mul] at h
  exact Int.natAbs_dvd_natAbs.mp h

theorem cutoff {c r s : Nat} {G H J K : Nat → Nat}
    (hc : 3 ≤ c) (hr : r ≤ c) (hs : s=1 ∨ s=2)
    (bg : Binary G) (bh : Binary H) (bj : Binary J) (bk : Binary K)
    (g0 : G 0 = 0) (h0 : H 0 = 0) (j0 : J 0 = 0)
    (ex : ∀ i, i<r → G i + H i + J i + K i ≤ 1)
    (before : ∀ i, i<r → conv J K i = conv G H i)
    (modular : (c : Int) ∣ 3*((conv J K r : Int) - conv G H r) - s) :
    c ≤ 20 := by
  by_cases h : conv J K r > conv G H r
  · let k := conv J K r - conv G H r
    have jump : conv J K r = k + conv G H r := by unfold k; omega
    have room := winner_size (r:=r) (u:=G) (v:=H) bj bk j0
      (fun i hi => by have := ex i hi; omega)
    have br := budget bj bk before jump
    have size := Int.le_of_dvd (by omega) modular
    have := bj r
    have h5 := positive_limit (k:=k) (w:=total r G+total r H) (c:=c)
      (by omega) (by omega) br
    omega
  · let k := conv G H r - conv J K r
    have jump : conv G H r = k + conv J K r := by unfold k; omega
    have room := negative_size bg bh g0 h0 ex
    have br := budget bg bh (fun i hi => (before i hi).symm) jump
    have size := Int.le_of_dvd (by omega) (Int.dvd_neg.mpr modular)
    exact negative_limit (k:=k) (w:=total r J+total r K) (c:=c) (by omega) (by omega) br

-- Integer coefficients allow T to have either sign.
abbrev Seq := Nat → Int
def isum (n : Nat) (f : Seq) : Int :=
  match n with
  | 0 => 0
  | i+1 => isum i f + f i

def prod (f g : Seq) (i : Nat) : Int :=
  isum (i+1) (fun j => f (i-j)*g j)

def delta (G H J K : Nat → Nat) (i : Nat) : Int :=
  (conv J K i : Int) - conv G H i

theorem past {T V : Seq} {c i : Nat}
    (h : ∀ j, j<i → (c : Int) ∣ V j) (unit : T 0 = 1) :
    (c : Int) ∣ prod T V i - V i := by
  have aux : ∀ n, n ≤ i → (c : Int) ∣ isum n (fun j => T (i-j)*V j) := by
    intro n
    induction n with
    | zero => intro; exact ⟨0,by simp [isum]⟩
    | succ n ih =>
      intro hn
      rw [isum]
      apply Int.dvd_add (ih (by omega))
      obtain ⟨a,ha⟩ := h n (by omega)
      exact ⟨T (i-n)*a, by rw [ha, Int.mul_left_comm]⟩
  simpa [prod, isum, unit] using aux i (by omega)

theorem extract_mod {T V Z : Seq} {p c i : Nat} {d : Int}
    (h : ∀ j, j<i → (c : Int) ∣ V j) (unit : T 0 = 1)
    (identity : prod T V i = (c : Int)*Z i + ((p : Int)-3*c)*d) :
    (c : Int) ∣ (p : Int)*d - V i := by
  have h1 := past h unit
  have h2 : (c : Int) ∣ prod T V i - (p : Int)*d := by
    refine ⟨Z i - 3*d, ?_⟩
    rw [identity, Int.sub_mul, Int.mul_sub, ← Int.mul_assoc (c : Int),
        Int.mul_comm (c : Int) 3]
    omega
  have t := Int.dvd_sub h1 h2
  rwa [show prod T V i - V i - (prod T V i - (p : Int)*d) = (p : Int)*d - V i by omega] at t

theorem change_mod {p c s : Nat} {v d : Int}
    (cop : Nat.gcd c p = 1)
    (h : (c : Int) ∣ (p : Int)*d - v)
    (hv : (c : Int) ∣ 3*v - (p : Int)*s) :
    (c : Int) ∣ 3*d - s := by
  apply cancel_prime cop
  have t := Int.dvd_add (Int.dvd_add (Int.dvd_add h h) h) hv
  rw [Int.mul_sub, Int.mul_left_comm (p : Int) 3]
  rw [show 3*((p : Int)*d) - (p : Int)*s = ((p : Int)*d-v + ((p : Int)*d-v) + ((p : Int)*d-v)) + (3*v-(p : Int)*s) by omega]
  exact t

theorem earlier_zero {p c r i : Nat} {G H J K : Nat → Nat}
    (cop : Nat.gcd c p = 1) (hr : r ≤ c) (hi : i<r)
    (bg : Binary G) (bh : Binary H) (bj : Binary J) (bk : Binary K)
    (ex : ∀ j, j<r → G j + H j + J j + K j ≤ 1)
    (h : (c : Int) ∣ (p : Int)*delta G H J K i) :
    conv J K i = conv G H i := by
  have space := slots (r:=i+1) (f:=G) (g:=H) (u:=J) (v:=K) (fun j hj => ex j (by omega))
  have hj := diagonal_le (f:=J) bk i
  have hk := diagonal_le (f:=K) bj i
  have hg := diagonal_le (f:=G) bh i
  have hh := diagonal_le (f:=H) bg i
  rw [conv_swap] at hk hh
  have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (cancel_prime cop _ h)
    (by unfold delta; omega)
  unfold delta at z
  omega

-- Local form of the vertical residual p - n*x - (p-2*n)*y.
def residual (p n x y : Nat) : Int :=
  (p : Int) - (n : Int)*x - ((p : Int)-2*n)*y

theorem residual_mod {p n c x y : Nat} (cn : 3*n=p+c) (h : x+y ≤ 3) :
    (c : Int) ∣ 3*residual p n x y - (p : Int)*((3-x-y : Nat) : Int) := by
  have hx := congrArg (fun t : Int => t*x) (show 3*(n : Int)=(p : Int)+c by omega)
  have hy := congrArg (fun t : Int => t*y) (show 3*(n : Int)=(p : Int)+c by omega)
  change 3*(n : Int)*x = ((p : Int)+c)*x at hx
  change 3*(n : Int)*y = ((p : Int)+c)*y at hy
  rw [Int.add_mul, Int.mul_assoc] at hx hy
  refine ⟨2*(y : Int)-x, ?_⟩
  unfold residual
  rw [show ((3-x-y : Nat) : Int) = 3-(x : Int)-y by omega,
      Int.sub_mul, Int.mul_assoc 2, Int.mul_sub, Int.mul_sub, Int.mul_sub,
      Int.mul_sub (p : Int), Int.mul_sub (p : Int), Int.mul_sub (c : Int),
      Int.mul_left_comm (c : Int) 2, Int.mul_comm (p : Int) 3]
  omega

theorem outer_pair {p n c x y : Nat} (cn : 3*n=p+c)
    (hx : x ≤ 2) (hy : y ≤ 2) (h : x+y=3) :
    (residual p n x y = 0 ∧ residual p n y x = c) ∨
    (residual p n x y = c ∧ residual p n y x = 0) := by
  have hh : (x=1 ∧ y=2) ∨ (x=2 ∧ y=1) := by omega
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [residual,Int.mul_comm _ 2] <;> omega

-- One side has no start. The other cannot afford both short ends.
theorem at_most_one {c d a b e f : Nat} {v w : Int}
    (cp : 0<c) (dp : 0<d) (ha : a≤1) (hb : b≤1) (he : e≤1) (hf : f≤1)
    (cost : ((c*a+d*b : Nat) : Int) ≤ v)
    (cost' : ((c*e+d*f : Nat) : Int) ≤ w)
    (cap : (v=0 ∧ w=c) ∨ (v=c ∧ w=0)) : a+b+e+f ≤ 1 := by
  have aux (x y : Nat) (xx : x≤1) (yy : y≤1) :
      (c*x+d*y=0 → x+y=0) ∧ (c*x+d*y≤c → x+y≤1) := by
    have : x=0 ∨ x=1 := by omega
    have h : y=0 ∨ y=1 := by omega
    rcases this with rfl|rfl <;> rcases h with rfl|rfl <;> simp <;> omega
  have l := aux a b ha hb
  have r := aux e f he hf
  omega


-- Convolution algebra on actual integer sequences, not uninterpreted polynomials.
def liftN (f : Nat → Nat) : Seq := fun i => f i
def plus (a b : Seq) : Seq := fun i => a i + b i
def minus (a b : Seq) : Seq := fun i => a i - b i
def scale (k : Int) (a : Seq) : Seq := fun i => k * a i
def tail (f : Seq) : Seq := fun i => f (i+1)
def delay (f : Seq) : Seq
  | 0 => 0
  | i+1 => f i

theorem isum_eq (n : Nat) (f g : Seq) (h : ∀ i, i<n → f i=g i) :
    isum n f = isum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [isum, isum, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem ishift (n : Nat) (f : Seq) : isum (n+1) f = f 0 + isum n (tail f) := by
  induction n with
  | zero => simp [isum]
  | succ n ih =>
    change isum (n+1) f + f (n+1) = f 0 + (isum n (tail f) + f (n+1))
    rw [ih,Int.add_assoc]

theorem irev (n : Nat) (f : Seq) : isum n (fun i => f (n-1-i)) = isum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ishift, isum]
    have h : isum n (tail (fun i => f (n+1-1-i))) = isum n f := by
      rw [← ih]
      apply isum_eq
      intro i _
      simp only [tail, show n+1-1-(i+1) = n-1-i by omega]
    rw [h]
    simp [Int.add_comm]

theorem commute (a b : Seq) : prod a b = prod b a := by
  funext n
  unfold prod
  rw [← irev (n+1) (fun j => b (n-j) * a j)]
  apply isum_eq
  intro i hi
  simp only [Nat.add_sub_cancel, show n-(n-i)=i by omega, Int.mul_comm]

theorem split (a b : Seq) (n : Nat) :
    prod a b (n+1) = a 0 * b (n+1) + prod (tail a) b n := by
  unfold prod
  rw [isum, Int.add_comm]
  simp only [Nat.sub_self]
  congr 1
  apply isum_eq
  intro i hi
  simp only [tail, show n+1-i = n-i+1 by omega]

theorem distribute (a b c : Seq) :
    prod (plus a b) c = plus (prod a c) (prod b c) := by
  funext n
  have h (k : Nat) : isum k (fun j => (a (n-j)+b (n-j))*c j) =
      isum k (fun j => a (n-j)*c j) + isum k (fun j => b (n-j)*c j) := by
    induction k with
    | zero => rfl
    | succ k hk => rw [isum,isum,isum,hk,Int.add_mul]; omega
  exact h (n+1)

theorem scaled (k : Int) (a b : Seq) :
    prod (scale k a) b = scale k (prod a b) := by
  funext n
  have h (m : Nat) : isum m (fun j => k*a (n-j)*b j) =
      k*isum m (fun j => a (n-j)*b j) := by
    induction m with
    | zero => simp [isum]
    | succ m ih => rw [isum, isum, ih, Int.mul_add, Int.mul_assoc]
  exact h (n+1)

theorem diff_prod (a b c : Seq) :
    prod (minus a b) c = minus (prod a c) (prod b c) := by
  have eq (x y : Seq) : minus x y = plus x (scale (-1) y) := by
    funext i; simp [minus,plus,scale,Int.sub_eq_add_neg]
  rw [eq,distribute,scaled,eq]

theorem associate (a b c : Seq) : prod (prod a b) c = prod a (prod b c) := by
  funext n
  induction n generalizing a with
  | zero => simp [prod,isum,Int.mul_assoc]
  | succ n ih =>
    have eq : prod a b = plus (scale (a 0) b) (delay (prod (tail a) b)) := by
      funext i; cases i with
      | zero => simp [prod,isum,plus,scale,delay]
      | succ i => exact split a b i
    rw [eq,distribute,scaled,split a]
    unfold plus scale
    rw [split (delay _)]
    simp only [delay,Int.zero_mul,Int.zero_add]
    exact congrArg (fun x => a 0 * prod b c (n+1) + x) (ih (tail a))

theorem lift_prod (f g : Nat → Nat) : prod (liftN f) (liftN g) = liftN (conv f g) := by
  funext n
  have h (m : Nat) : isum m (fun i => (f (n-i) : Int)*g i) =
      (total m (fun i => g i*f (n-i)) : Int) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [isum,total,ih,Int.ofNat_add,Int.ofNat_mul,Int.mul_comm (f _ : Int)]
  change _ = (conv f g n : Int)
  rw [conv_swap]
  exact h (n+1)

-- H denotes G*, K denotes J*. W' is the reflected difference of
-- horizontal starts. Y' denotes the short profile in the reverse direction.
theorem equation_three (G H J K : Nat → Nat) (T V W W' Y Y' : Seq) (a b : Int)
    (scan : V = plus (prod (liftN G) Y) (prod (liftN J) Y'))
    (eq2 : prod T Y = minus (scale a W') (scale b (minus (liftN H) (liftN J))))
    (reflected : prod T Y' = minus (scale a W) (scale b (minus (liftN G) (liftN K)))) :
    ∀ i, prod T V i = a*(prod W' (liftN G) i + prod W (liftN J) i) +
      b*delta G H J K i := by
  have move (P Q : Seq) : prod (prod P Q) T = prod (prod T Q) P := by
    rw [associate,commute P (prod Q T),commute Q T]
  intro i
  rw [commute T V, scan, distribute, move, move, eq2, reflected]
  simp only [diff_prod,scaled,lift_prod,minus,scale,plus,delta,liftN]
  simp only [Int.mul_sub,Int.mul_add]
  rw [conv_swap H G,conv_swap K J,conv_swap J G]
  omega

/-- The normalized data at the first depth r with pair sum below 3.
G,H,J,K denote G,G*,J,J* respectively. Top counts cells of the single
horizontal top copy in each opposite pair. -/
structure LocalData (p n c d r : Nat) where
  x : Nat → Nat
  y : Nat → Nat
  top : Nat → Nat
  G : Nat → Nat
  H : Nat → Nat
  J : Nat → Nat
  K : Nat → Nat
  T : Seq
  cn : 3*n=p+c
  minority : 2*p ≤ 5*n
  cp : 0 < c
  dp : 0 < d
  cop : Nat.gcd c p = 1
  bg : Binary G
  bh : Binary H
  bj : Binary J
  bk : Binary K
  g0 : G 0 = 0
  h0 : H 0 = 0
  j0 : J 0 = 0
  t0 : T 0 = 1
  pair : ∀ i, i<r → x i ≤ 2 ∧ y i ≤ 2 ∧ x i+y i=3
  first : 1 ≤ x r + y r ∧ x r + y r < 3
  left : ∀ i, i<r → ((c*G i+d*J i : Nat) : Int) ≤ residual p n (x i) (y i)
  right : ∀ i, i<r → ((c*K i+d*H i : Nat) : Int) ≤ residual p n (y i) (x i)
  cover : ∀ i, i<r →
    (residual p n (x i) (y i) = 0 ∨ residual p n (y i) (x i) = 0) → 1 ≤ top i
  capacity : total r top ≤ c

structure Prefix (p n c d r : Nat) extends LocalData p n c d r where
  Z : Seq
  eq3 : ∀ i, i≤r → prod T (fun j => residual p n (x j) (y j)) i =
    (c : Int)*Z i + ((p : Int)-3*c)*delta G H J K i

/-- Main conditional theorem. Neither the jump congruence nor the
triangular pair estimate is an input. -/
theorem prime_side_bound {p n c d r : Nat} (D : Prefix p n c d r) :
    c ≤ 20 ∧ p ≤ 100 := by
  have hcn := D.cn
  have hm := D.minority
  by_cases hc : c < 3
  · omega
  have pair := fun i (hi : i < r) =>
    outer_pair hcn (D.pair i hi).1 (D.pair i hi).2.1 (D.pair i hi).2.2
  have hr : r ≤ c := by
    refine Nat.le_trans ?_ D.capacity
    have h : total r (fun _ => 1) ≤ total r D.top := by
      apply total_mono
      intro i hi
      exact D.cover i hi (by have := pair i hi; omega)
    simpa only [total_ones] using h
  have ex : ∀ i, i<r → D.G i + D.H i + D.J i + D.K i ≤ 1 := by
    intro i hi
    have := at_most_one D.cp D.dp (D.bg i) (D.bj i) (D.bk i) (D.bh i)
      (D.left i hi) (D.right i hi) (pair i hi)
    omega
  have vdiv : ∀ i, i<r → (c : Int) ∣ residual p n (D.x i) (D.y i) := by
    intro i hi
    rcases pair i hi with h|h <;> rw [h.1] <;> simp
  have hmod := fun i (hi : i ≤ r) =>
    extract_mod (fun j hj => vdiv j (by omega)) D.t0 (D.eq3 i hi)
  have prev : ∀ i, i<r → conv D.J D.K i = conv D.G D.H i := by
    intro i hi
    apply earlier_zero D.cop hr hi D.bg D.bh D.bj D.bk ex
    simpa using Int.dvd_add (hmod i (by omega)) (vdiv i hi)
  have bound := D.first
  have modr := change_mod D.cop (hmod r (by omega))
    (residual_mod (x:=D.x r) (y:=D.y r) hcn (by omega))
  have result := cutoff (s:=3-D.x r-D.y r) (by omega) hr (by omega)
    D.bg D.bh D.bj D.bk D.g0 D.h0 D.j0 ex prev modr
  omega

/-- The two coefficient identities from (2) and a vertical scan.
The two directions are separate inputs. No reversal law is assumed
beyond the supplied equations, and no global tiling is required. -/
structure Scans (p n c d r : Nat) extends LocalData p n c d r where
  Y : Seq
  Y' : Seq
  W : Seq
  W' : Seq
  scan : ∀ i, i≤r → residual p n (x i) (y i) =
    plus (prod (liftN G) Y) (prod (liftN J) Y') i
  eq2 : prod T Y = minus (scale c W')
    (scale ((p : Int)-3*c) (minus (liftN H) (liftN J)))
  reflected : prod T Y' = minus (scale c W)
    (scale ((p : Int)-3*c) (minus (liftN G) (liftN K)))

def Scans.prefix {p n c d r : Nat} (D : Scans p n c d r) : Prefix p n c d r where
  toLocalData := D.toLocalData
  Z i := prod D.W' (liftN D.G) i + prod D.W (liftN D.J) i
  eq3 := by
    intro i hi
    rw [← equation_three D.G D.H D.J D.K D.T _ D.W D.W' D.Y D.Y'
      c ((p : Int)-3*c) rfl D.eq2 D.reflected i]
    apply isum_eq
    intro j hj
    dsimp only
    rw [D.scan j (by omega)]

theorem bound_from_scans {p n c d r : Nat} (D : Scans p n c d r) :
    c ≤ 20 ∧ p ≤ 100 := prime_side_bound D.prefix

theorem unit_prod (f : Seq) : prod (fun i => if i=0 then 1 else 0) f = f := by
  funext n
  have z (k : Nat) (hk : k ≤ n) :
      isum k (fun j => (if n-j=0 then (1:Int) else 0)*f j) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [isum, ih (by omega), if_neg (show n-k≠0 by omega)]
      simp
  unfold prod
  rw [isum, z n (by omega)]
  simp

-- Positive control: synthetic local data, not a tiling.
-- G=z, H=z², K=1, J=0, T=1, Y=4+5z², Y'=3+z, W=1, W'=1+z².
def control : Scans 11 5 4 3 3 where
  x i := if i=0 ∨ i=2 then 2 else 1
  y i := if i=1 then 2 else 1
  top _ := 1
  G i := if i=1 then 1 else 0
  H i := if i=2 then 1 else 0
  J _ := 0
  K i := if i=0 then 1 else 0
  T i := if i=0 then 1 else 0
  Y i := if i=0 then 4 else if i=2 then 5 else 0
  Y' i := if i=0 then 3 else if i=1 then 1 else 0
  W i := if i=0 then 1 else 0
  W' i := if i=0 ∨ i=2 then 1 else 0
  cn := by decide
  minority := by decide
  cp := by decide
  dp := by decide
  cop := by decide
  bg := by intro i; dsimp only; split <;> decide
  bh := by intro i; dsimp only; split <;> decide
  bj := by intro i; exact Nat.zero_le _
  bk := by intro i; dsimp only; split <;> decide
  g0 := rfl
  h0 := rfl
  j0 := rfl
  t0 := rfl
  pair := by intro i hi; have : i=0 ∨ i=1 ∨ i=2 := by omega
             rcases this with rfl|rfl|rfl <;> decide
  first := by decide
  left := by intro i hi; have : i=0 ∨ i=1 ∨ i=2 := by omega
             rcases this with rfl|rfl|rfl <;> decide
  right := by intro i hi; have : i=0 ∨ i=1 ∨ i=2 := by omega
              rcases this with rfl|rfl|rfl <;> decide
  cover := by intro i hi _; decide
  capacity := by decide
  scan := by intro i hi; have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
             rcases this with rfl|rfl|rfl|rfl <;> decide
  eq2 := by
    rw [unit_prod]
    funext i
    by_cases h : i=0
    · subst i; rfl
    by_cases j : i=2
    · subst i; rfl
    simp [minus,scale,liftN,h,j]
  reflected := by
    rw [unit_prod]
    funext i
    by_cases h : i=0
    · subst i; rfl
    by_cases j : i=1
    · subst i; rfl
    simp [minus,scale,liftN,h,j]

example : delta control.G control.H control.J control.K 3 = -1 := by decide

#print axioms bound_from_scans
#print axioms control
end Opposite
