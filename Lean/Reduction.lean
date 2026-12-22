import Corners
namespace Opposite
namespace Edges
variable {p c d : Nat} (E : Edges p c d)
def i := E.l.a+E.r.a+E.t.a+E.b.a
def j := E.l.b+E.r.b+E.t.b+E.b.b
def turn : Edges p d c where
  l:=E.l.rev
  r:=E.r.rev
  t:=E.t.rev
  b:=E.b.rev
  u:=E.v
  v:=E.u
  sum:=by simp only [Mask.turn]; exact E.sum
  positive:=by simp only [Mask.turn]; exact E.positive
  unequal:=fun h => by simp only [Mask.turn]; exact E.unequal (Ne.symm h)
  four:=by simp only [Mask.turn]; exact E.four
  meet:=by simp only [Mask.turn]; exact E.meet

theorem mass : E.i*c+E.j*d=p ∧ E.i*E.u+E.j*E.v=4 := by
  have s := E.sum
  have f := E.four
  unfold Mask.pay at s f
  unfold i j
  simp only [Nat.add_mul]
  omega

include E in
theorem different (hp : 100<p) (prime : ∀ k, k∣p → k=1 ∨ k=p) : c≠d := by
  intro h
  have e := E.mass.1
  rw [show E.i*c=E.i*d by exact congrArg (fun z => E.i*z) h,← Nat.add_mul] at e
  have small : E.i+E.j≤8 := by
    unfold i j
    have := E.l.ha; have := E.r.ha; have := E.t.ha; have := E.b.ha
    have := E.l.hb; have := E.r.hb; have := E.t.hb; have := E.b.hb
    omega
  have one := prime (E.i+E.j) ⟨d,e.symm⟩
  have pos (a : Mask) (z : 0<a.pay c d) : 1≤a.a+a.b := by
    by_cases b : a.a=0 ∧ a.b=0
    · simp [Mask.pay,b.1,b.2] at z
    omega
  have u := pos E.t E.positive.1
  have v := pos E.b E.positive.2
  unfold i j at one
  unfold i j at small
  omega

theorem bits (diff : c≠d) :
    (E.l.a≠E.r.a ∨ E.l.b≠E.r.b) ∧ (E.t.a≠E.b.a ∨ E.t.b≠E.b.b) ∧
    1≤E.t.a+E.t.b ∧ 1≤E.b.a+E.b.b := by
  have dif (x y : Mask) (h : x.pay c d≠y.pay c d) : x.a≠y.a ∨ x.b≠y.b := by
    by_cases e : x.a=y.a
    · right; intro u; exact h (by simp [Mask.pay,e,u])
    exact Or.inl e
  have pos (x : Mask) (z : 0<x.pay c d) : 1≤x.a+x.b := by
    by_cases b : x.a=0 ∧ x.b=0
    · simp [Mask.pay,b.1,b.2] at z
    omega
  have t := E.unequal diff
  exact ⟨dif _ _ t.1,dif _ _ t.2,pos _ E.positive.1,pos _ E.positive.2⟩

theorem forbidden (diff : c≠d) (a : E.i=3) (b : E.j=2) : False := by
  have f := E.mass.2
  rw [a,b] at f
  have z : E.u=0 := by omega
  have meet := E.meet
  have need (x : Mask) (h : 0<x.pay E.u E.v) : x.b=1 := by
    by_cases v : x.b=0
    · simp [Mask.pay,z,v] at h
    have := x.hb
    omega
  have w := (Or.imp (fun h => And.intro (need _ h.1) (need _ h.2))
    (fun h => And.intro (need _ h.1) (need _ h.2)) meet)
  have masks := E.bits diff
  unfold i at a
  unfold j at b
  have := E.l.ha; have := E.r.ha; have := E.t.ha; have := E.b.ha
  omega

theorem choices (hp : 100<p) (prime : ∀ k, k∣p → k=1 ∨ k=p)
    (ord : E.j≤E.i) : (E.i=2 ∨ E.i=3) ∧ E.j=1 := by
  have diff := E.different hp prime
  have bad : ¬(E.i=3 ∧ E.j=2) := fun h => E.forbidden diff h.1 h.2
  have a : ¬(E.i=4 ∧ E.j=2) := by
    intro h
    have t := E.mass.1
    rw [h.1,h.2] at t
    have := prime 2 ⟨2*c+d,by omega⟩
    omega
  have b : ¬(E.i=2 ∧ E.j=2) := by
    intro h
    have t := E.mass.1
    rw [h.1,h.2] at t
    have := prime 2 ⟨c+d,by omega⟩
    omega
  have g : ¬(E.i=3 ∧ E.j=3) := by
    intro h
    have t := E.mass.1
    rw [h.1,h.2] at t
    have := prime 3 ⟨c+d,by omega⟩
    omega
  have masks := E.bits diff
  have := E.l.ha; have := E.r.ha; have := E.t.ha; have := E.b.ha
  have := E.l.hb; have := E.r.hb; have := E.t.hb; have := E.b.hb
  have size : 1≤E.j ∧ 3≤E.i+E.j ∧ E.i≤4 ∧ (E.i=4 → E.j=2) := by
    unfold i j; omega
  have eq : E.i=2 ∨ E.i=3 ∨ E.i=4 := by omega
  rcases eq with ii|ii|ii <;> omega

theorem normalized (hp : 100<p) (prime : ∀ k, k∣p → k=1 ∨ k=p)
    (ord : E.j≤E.i) :
    ((E.l.pay c d=0 ∧ E.r.pay c d=c) ∨ (E.l.pay c d=c ∧ E.r.pay c d=0)) ∧
    (E.t.pay c d=c ∨ E.b.pay c d=c) ∧ (c:Int) ∣ (p:Int)-d := by
  obtain ⟨h,k⟩ := E.choices hp prime ord
  have q := E.mass.1
  rw [k,Nat.one_mul] at q
  have dv : (c:Int) ∣ (p:Int)-d := by
    refine ⟨E.i,?_⟩
    rw [Int.mul_comm,← Int.natCast_mul]; omega
  have masks := E.bits (E.different hp prime)
  have := E.l.ha; have := E.r.ha; have := E.t.ha; have := E.b.ha
  have := E.l.hb; have := E.r.hb; have := E.t.hb; have := E.b.hb
  unfold j at k
  have v : E.l.b=0 ∧ E.r.b=0 := by omega
  have x : (E.l.a=0 ∧ E.r.a=1) ∨ (E.l.a=1 ∧ E.r.a=0) := by omega
  have y : (E.t.a=1 ∧ E.t.b=0) ∨ (E.b.a=1 ∧ E.b.b=0) := by omega
  refine ⟨?_,?_,dv⟩
  · rcases x with ⟨u,w⟩|⟨u,w⟩ <;> simp [Mask.pay,v.1,v.2,u,w]
  · rcases y with ⟨u,w⟩|⟨u,w⟩
    · left; simp [Mask.pay,u,w]
    · right; simp [Mask.pay,u,w]
end Edges
end Opposite
