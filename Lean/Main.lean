import Reduction

namespace Opposite.Board
variable {p L M : Nat} (B : Board p L M)

theorem conclude {c d : Nat} (D : Readings p B.left B.right c d)
    (ends : (B.X 0=2 ∧ B.X (p-1)=1) ∨ (B.X 0=1 ∧ B.X (p-1)=2))
    (cp : 0<c) (dp : 0<d) (ne : c≠d)
    (vw : (B.left 0=0 ∧ B.right 0=c) ∨ (B.left 0=c ∧ B.right 0=0))
    (side : B.top 0=c ∨ B.top (p-1)=c) (cd : (c:Int) ∣ (p:Int)-d) :
    p≤100 := by
  have odd := B.odd
  have ex : ∃ t, t<p ∧ B.top t=c ∧ B.X t≤2 ∧ B.X (p-1-t)≤2 := by
    rcases side with h|h
    · exact ⟨0,by omega,h,by simp only [Nat.sub_zero]; omega⟩
    · exact ⟨p-1,by omega,h,by simp only [Nat.sub_self]; omega⟩
  obtain ⟨t,ht,tc,mx⟩ := ex
  let Z : Counts := fun i => B.X (p-1-i)
  have e (i : Nat) (hi : i<p) :
      B.H.front p*B.X i+B.H.back p*Z i+B.left i=p := B.column hi
  have f (i : Nat) (hi : i<p) :
      B.H.front p*Z i+B.H.back p*B.X i+B.right i=p := by
    have h := B.column (i:=p-1-i) (by omega)
    rw [show p-1-(p-1-i)=i by omega] at h
    exact h
  rcases ends with ⟨a,b⟩|⟨a,b⟩
  · exact (B.equations rfl e f a b D cp dp ne cd vw ht tc mx (fun _ => rfl)).2
  · exact (B.equations (a:=B.H.back p) (b:=B.H.front p) (x:=Z) (y:=B.X)
      (Nat.add_comm _ _) (fun i hi => by rw [Nat.add_comm (_*_)]; exact e i hi)
      (fun i hi => by rw [Nat.add_comm (_*_)]; exact f i hi)
      b a D cp dp ne cd vw ht tc mx (fun _ => Nat.add_comm _ _)).2

/-- Large-prime obstruction from cell coverage, with no hypotheses on scans,
height relative to the midpoint, or the arrangements of the boundary copies. -/
theorem singleton (hp : 100<p)
    (lo : 0<B.X 0) (hi : 0<B.X (p-1)) (cy : 0<B.Y 0) (dr : 0<B.Y L) :
    B.X 0=1 ∧ B.X (p-1)=1 := by
  have small := B.pair_max (i:=0) (by omega)
  rw [Nat.sub_zero] at small
  by_cases solved : B.X 0=1 ∧ B.X (p-1)=1
  · exact solved
  have ends : (B.X 0=2 ∧ B.X (p-1)=1) ∨ (B.X 0=1 ∧ B.X (p-1)=2) := by omega
  let E := B.edges cy dr ends
  have diff := E.different hp B.prime
  obtain ⟨l,r,t,b⟩ := B.extreme
  by_cases ord : E.j≤E.i
  · have h := E.normalized hp B.prime ord
    change ((B.west.pay (B.Y 0) (B.Y L)=0 ∧ B.east.pay (B.Y 0) (B.Y L)=B.Y 0) ∨
      (B.west.pay (B.Y 0) (B.Y L)=B.Y 0 ∧ B.east.pay (B.Y 0) (B.Y L)=0)) ∧
      (B.north.pay (B.Y 0) (B.Y L)=B.Y 0 ∨ B.south.pay (B.Y 0) (B.Y L)=B.Y 0) ∧ _ at h
    rw [l,r,t,b] at h
    have := B.conclude B.readings ends cy dr diff h.1 h.2.1 h.2.2
    omega
  · have h := E.turn.normalized hp B.prime (show E.i≤E.j by omega)
    simp only [Edges.turn,Mask.turn] at h
    change ((B.west.pay (B.Y 0) (B.Y L)=0 ∧ B.east.pay (B.Y 0) (B.Y L)=B.Y L) ∨
      (B.west.pay (B.Y 0) (B.Y L)=B.Y L ∧ B.east.pay (B.Y 0) (B.Y L)=0)) ∧
      (B.north.pay (B.Y 0) (B.Y L)=B.Y L ∨ B.south.pay (B.Y 0) (B.Y L)=B.Y L) ∧ _ at h
    rw [l,r,t,b] at h
    have := B.conclude B.readings.swapEnds ends dr cy (Ne.symm diff) h.1 h.2.1 h.2.2
    omega

#print axioms singleton
end Opposite.Board

namespace Opposite

theorem full_center {p M : Nat} {F : Family} (odd : p=2*M+1) (ok : F.legal p (p-1))
    (T : Grid) : F.strip p (p-1) T M M = F.count p * T M M := by
  have s : p-(p-1)=1 := by omega
  unfold Family.legal at ok
  rw [s] at ok
  obtain ⟨a,b,c,d⟩ := ok
  have single (f g : Counts) (h : Fits 1 f) : conv f g M = total p f*g M := by
    rw [padded g h,shorten h (by omega)]
    simp [total]
  unfold Family.strip Family.count Family.front Family.back
  rw [show p-1-M=M by omega,single _ _ a,single _ _ b,single _ _ c,single _ _ d,
    show flip (p-1+1) (T M) M=T M M by
      unfold flip; rw [if_pos (by omega),show p-1+1-1-M=M by omega]]
  simp only [Nat.add_mul]

/-- Only the side, last short index, prototype, and two families of starts are inputs.
Every board cell is covered once. No majority or midpoint convention is required. -/
theorem full_width {p L : Nat} (T : Grid) (H V : Family)
    (hp : 100<p) (prime : ∀ k, k∣p → k=1 ∨ k=p)
    (small : L<p) (fit : ∀ i, Fits (L+1) (T i))
    (hl : H.legal p L) (vl : V.legal p L)
    (copies : H.count p + V.count p=p)
    (partition : ∀ i, i<p → ∀ j, j<p → H.strip p L T i j + V.strip p L T j i = 1)
    (lo : 0<cols p T 0) (hi : 0<cols p T (p-1))
    (cy : 0<rows p T 0) (dr : 0<rows p T L) :
    cols p T 0=1 ∧ cols p T (p-1)=1 := by
  have odd : p=2*(p/2)+1 := by
    by_cases h : p=2*(p/2)
    · have := prime 2 ⟨p/2,h⟩; omega
    omega
  by_cases square : L=p-1
  · subst L
    have a := partition (p/2) (by omega) (p/2) (by omega)
    rw [full_center odd hl,full_center odd vl,← Nat.add_mul,copies] at a
    have := Nat.le_of_dvd (show 0<1 by omega) (show p∣1 from ⟨_,a.symm⟩)
    omega
  by_cases more : V.count p < H.count p
  · let B : Board p L (p/2) := ⟨T,H,V,odd,prime,small,fit,hl,vl,copies,more,partition⟩
    exact B.singleton hp lo hi cy dr
  · let B : Board p L (p/2) :=
      ⟨T,V,H,odd,prime,small,fit,vl,hl,by omega,by omega,
       fun i x j y => by rw [Nat.add_comm]; exact partition j y i x⟩
    exact B.singleton hp lo hi cy dr

#print axioms full_width
end Opposite
