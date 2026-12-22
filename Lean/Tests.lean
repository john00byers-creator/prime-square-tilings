import Main
namespace Opposite.Tests

def unitRow : Counts := fun j => if j=0 then 1 else 0
def zero : Counts := fun _ => 0
def bar (p : Nat) : Grid := fun x j => if x<p then unitRow j else 0
def starts (p : Nat) : Counts := fun j => if j<p then 1 else 0

theorem none (p : Nat) : total p zero=0 := by
  induction p with
  | zero => rfl
  | succ n ih => rw [step,ih]; rfl

theorem empty (f : Counts) (j : Nat) : conv zero f j=0 := by
  unfold conv
  rw [← none (j+1)]
  exact total_eq fun _ _ => by simp [zero]

theorem identity (f : Counts) (j : Nat) : conv f unitRow j=f j := by
  rw [conv_swap,padded f (n:=1) (by
    intro k hk; simp [unitRow,show k≠0 by omega])]
  simp [total,unitRow]

/-- A complete family of genuine bar partitions satisfies the geometric assumptions. -/
theorem bar_control {p : Nat} (hp : 100<p) (prime : ∀ k, k∣p → k=1 ∨ k=p) :
    cols p (bar p) 0=1 ∧ cols p (bar p) (p-1)=1 := by
  let H : Family := ⟨starts p,zero,zero,zero⟩
  let V : Family := ⟨zero,zero,zero,zero⟩
  have fit (i : Nat) : Fits 1 (bar p i) := by
    intro k hk; simp [bar,unitRow,show k≠0 by omega]
  have one (i : Nat) (hi : i<p) : cols p (bar p) i=1 := by
    unfold cols; rw [shorten (fit i) (by omega)]
    simp [bar,total,unitRow,hi]
  have rows0 : 0<rows p (bar p) 0 := by
    have e : rows p (bar p) 0=p := by
      unfold rows
      rw [total_eq (g:=fun _ => 1) (fun i hi => by simp [bar,hi,unitRow]),total_ones]
    omega
  have z : Fits (p-0) zero := fun _ _ => rfl
  apply full_width (L:=0) (bar p) H V hp prime (by omega) fit
    ⟨fun j hj => by change starts p j=0; simp [starts,show ¬j<p by omega],z,z,z⟩ ⟨z,z,z,z⟩
    _ _ (by rw [one 0 (by omega)]; omega) (by rw [one _ (by omega)]; omega) rows0 rows0
  · have a : total p (starts p) = p := by
      rw [total_eq (g:=fun _ => 1) (fun i hi => by simp [starts,hi]),total_ones]
    simp [H,V,Family.count,Family.front,Family.back,a,none]
  · intro i hi j hj
    have h : bar p i=unitRow := by funext k; simp [bar,hi]
    simp only [H,V,Family.strip,empty,h,identity]
    simp [starts,hj]

-- An asymmetric slice shifted by one, then read backwards with a trailing gap.
example : conv (fun i => if i=1 then 1 else 0) (fun i => if i=2 then 3 else 0) 3=3 := by decide
example : flip 5 (fun i => if i=1 then 1 else 0) 3=1 := by decide

#print axioms bar_control
end Opposite.Tests
