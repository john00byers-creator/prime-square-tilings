import Opposite
namespace Opposite

abbrev Counts := Nat → Nat

def scan (G J Y R : Counts) (i : Nat) := conv G Y i + conv J R i

theorem scan_eq (G J Y R : Counts) :
    liftN (scan G J Y R) = plus (prod (liftN G) (liftN Y)) (prod (liftN J) (liftN R)) := by
  rw [lift_prod, lift_prod]
  funext i
  simp [plus, liftN, scan]

/-- Eliminate the forward short profile directly between the two column scans. -/
theorem eliminate (G H J K Y R : Counts) :
    minus (prod (liftN K) (liftN (scan G J Y R)))
      (prod (liftN G) (liftN (scan K H Y R))) = prod (liftN R) (delta G H J K) := by
  have move (P Q S : Seq) : prod (prod P Q) S = prod (prod P S) Q := by
    rw [associate, commute Q S, associate]
  have e : delta G H J K =
      minus (prod (liftN J) (liftN K)) (prod (liftN G) (liftN H)) := by
    rw [lift_prod,lift_prod]; rfl
  rw [scan_eq,scan_eq,commute (liftN K),commute (liftN G) (plus _ _),
      distribute,distribute,move (liftN G),move (liftN J),move (liftN K),move (liftN H),
      commute (liftN K) (liftN G), commute (liftN H) (liftN G),
      commute (liftN R),e,diff_prod]
  funext i; simp only [minus,plus]; omega

theorem pastAny {T V : Seq} {c i : Nat}
    (h : ∀ j, j<i → (c : Int) ∣ V j) :
    (c : Int) ∣ prod T V i - T 0 * V i := by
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
  simpa [prod, isum] using aux i (by omega)

theorem scan_mod {G H J K Y R : Counts} {c p i : Nat}
    (k : K 0 = 1) (g : G 0 = 0) (cd : (c:Int) ∣ (p:Int) - R 0)
    (left : ∀ j, j<i → (c:Int) ∣ liftN (scan G J Y R) j)
    (right : ∀ j, j<i → (c:Int) ∣ liftN (scan K H Y R) j)
    (before : ∀ j, j<i → (c:Int) ∣ delta G H J K j) :
    (c:Int) ∣ (p:Int)*delta G H J K i - liftN (scan G J Y R) i := by
  have l := pastAny (T:=liftN K) left
  have r := pastAny (T:=liftN G) right
  rw [show liftN K 0 = 1 by simp [liftN,k], Int.one_mul] at l
  rw [show liftN G 0 = 0 by simp [liftN,g], Int.zero_mul, Int.sub_zero] at r
  have t := Int.dvd_sub (Int.dvd_sub l r) (pastAny (T:=liftN R) before)
  have e := congrFun (eliminate G H J K Y R) i
  unfold minus at e
  have b : (c:Int) ∣ (p:Int)*delta G H J K i - liftN R 0*delta G H J K i := by
    rw [← Int.sub_mul]
    obtain ⟨a,ha⟩ := cd
    exact ⟨a*delta G H J K i, by rw [← Int.mul_assoc, ← ha]; rfl⟩
  obtain ⟨a,ha⟩ := Int.dvd_add b t
  exact ⟨a, by omega⟩

theorem term_le {i n : Nat} (f : Counts) (h : i<n) : f i ≤ total n f :=
  Nat.le_trans (Nat.le_add_left _ _) (prefix_le f (show i+1 ≤ n by omega))

theorem cost (G J Y R : Counts) (i : Nat) : Y 0*G i + R 0*J i ≤ scan G J Y R i := by
  have h (f g : Counts) : g 0*f i ≤ conv f g i := by
    simpa [Nat.mul_comm,conv] using
      term_le (fun j => f j*g (i-j)) (show i<i+1 by omega)
  exact Nat.add_le_add (h G Y) (h J R)

structure Sides (p n c d r : Nat) where
  x : Nat → Nat
  y : Nat → Nat
  top : Nat → Nat
  G : Nat → Nat
  H : Nat → Nat
  J : Nat → Nat
  K : Nat → Nat
  Y : Counts
  R : Counts
  y0 : Y 0 = c
  last : R 0 = d
  cd : (c:Int) ∣ (p:Int) - d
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
  k0 : K 0 = 1
  pair : ∀ i, i<r → x i ≤ 2 ∧ y i ≤ 2 ∧ x i+y i=3
  first : 1 ≤ x r + y r ∧ x r + y r < 3
  left : ∀ i, i≤r → liftN (scan G J Y R) i = residual p n (x i) (y i)
  right : ∀ i, i≤r → liftN (scan K H Y R) i = residual p n (y i) (x i)
  cover : ∀ i, i<r →
    (residual p n (x i) (y i) = 0 ∨ residual p n (y i) (x i) = 0) → 1 ≤ top i
  capacity : total r top ≤ c

theorem bound_from_sides {p n c d r : Nat} (D : Sides p n c d r) :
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
      (by rw [← D.left i (by omega)]; apply Int.ofNat_le.mpr; simpa only [D.y0,D.last] using cost D.G D.J D.Y D.R i)
      (by rw [← D.right i (by omega)]; apply Int.ofNat_le.mpr; simpa only [D.y0,D.last] using cost D.K D.H D.Y D.R i) (pair i hi)
    omega
  have vdiv : ∀ i, i<r → (c : Int) ∣ residual p n (D.x i) (D.y i) := by
    intro i hi
    rcases pair i hi with h|h <;> rw [h.1] <;> simp
  have hmod : ∀ i, i≤r → (c:Int) ∣ (p:Int)*delta D.G D.H D.J D.K i -
      residual p n (D.x i) (D.y i) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      rw [← D.left i hi]
      apply scan_mod D.k0 D.g0 (by rw [D.last]; exact D.cd)
      · intro j hj
        rw [D.left j (by omega)]
        exact vdiv j (by omega)
      · intro j hj
        rw [D.right j (by omega)]
        rcases pair j (by omega) with h|h <;> rw [h.2] <;> simp
      · intro j hj
        apply cancel_prime D.cop
        simpa using Int.dvd_add (ih j hj (by omega)) (vdiv j (by omega))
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
end Opposite
