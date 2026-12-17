module
public import BHPT.PathChestPressureSelect

@[expose] public section

/-! The pre-D score test is independent of all future E side words.
Combining its realized projections with the controlled word selection
gives the full physical pricing input for the post-D graph. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine EFlip RoleFrame Wire

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)
  {G₀ : Graph (hostOrder b)} {j : Nat} {S : Fin j→AtomTemplate (hostOrder b) m}
  {w d l h U V fm fp : Rat}

def rootScope (a : Fin t) (x : Fin (hostOrder b)) : Prop :=
  x=E.start a ∨ x=E.stop a ∨ E.free (E.origin a).1 x=true

theorem roots_captured (a : Fin t) (Y : List (Fin (hostOrder b)))
    (c : covered (originPiece E a) Y) : ∀ x∈Y,rootScope E a x := by
  intro x hx
  obtain ⟨i,hi⟩ := c x hx
  unfold Piece.pool at hi
  split at hi
  · exact .inl (List.mem_singleton.mp hi)
  split at hi
  · exact .inr (.inl (List.mem_singleton.mp hi))
  exact .inr (.inr ((Bool.and_eq_true_iff.mp (List.mem_filter.mp hi).2).1))

theorem scope_transport {J : EBook I G t}
    (origin : J.origin=E.origin) (free : J.free=E.free)
    (a : Fin t) (x : Fin (hostOrder b)) :
    rootScope J a x ↔ rootScope E a x := by
  cases E
  cases J
  dsimp only at origin free
  subst_vars
  rfl

structure PoolScores (G₀ : Graph (hostOrder b)) (S : Fin j→AtomTemplate (hostOrder b) m)
    (q : BulkSite (hostOrder b) m j → Rat) (w d l h Δ : Rat) : Prop where
  w0 : 0<w
  d0 : 0<d
  l0 : 0<l
  h0 : 0<h
  score : ∀ a s (Y : List (Fin (hostOrder b))),
    Y.Nodup → Y.length≤2 → (∀ y∈Y,rootScope E a y) →
    let f := (menu S G₀ (roleGate E.free E.side (E.origin a).1 s) Y).score q
    l*(w*d^Y.length)+8+Δ*(hostOrder b:Rat)≤f ∧ f+Δ*(hostOrder b:Rat)≤h*(w*d^Y.length)

theorem reuse_frozen_scores
    (P : PaidOrdinaryAtoms S) {q : BulkSite (hostOrder b) m j→Rat} {Δ : Rat}
    (post : G=GraphRemainder G₀ (P.choices.flatMap AtomChoice.edges))
    (read : ∀ a s (Y : List (Fin (hostOrder b))), Y.Nodup → Y.length≤2 →
      Read (menu S G₀ (roleGate E.free E.side a s) Y) P q Δ)
    (sc : PoolScores E G₀ S q w d l h Δ)
    {J : EBook I G t} (origin : J.origin=E.origin) (side : J.side=E.side)
    (free : J.free=E.free) :
    ∀ a,PoolWindow (originPiece J a) w d l h := by
  apply pool_window_read J P (q:=q) (Δ:=Δ) post _ sc.w0 sc.d0 sc.l0 sc.h0
  · intro a i Y nd size cov
    rw [origin,side,free]
    exact sc.score _ _ _ nd size (fun y m => (scope_transport E origin free a y).mp
      (roots_captured J a Y cov y m))
  · rw [free,side]; exact read

theorem select_fixed_pressure
    (P : PaidOrdinaryAtoms S) {q : BulkSite (hostOrder b) m j→Rat} {Δ : Rat}
    (post : G=GraphRemainder G₀ (P.choices.flatMap AtomChoice.edges))
    (read : ∀ a s (Y : List (Fin (hostOrder b))), Y.Nodup → Y.length≤2 →
      Read (menu S G₀ (roleGate E.free E.side a s) Y) P q Δ)
    (sc : PoolScores E G₀ S q w d l h Δ)
    {N K r : Nat} {ε : Rat}
    (n : 0<N) (nu : (N:Rat)≤U) (nv : (N:Rat)≤V)
    (d1 : d≤1) (hm : 123/100≤fm ∧ fm≤127/100) (hp : 123/100≤fp ∧ fp≤127/100)
    {Q : RawWindow} (pre : BeforeWords E d Q)
    (small : Q.anchors+Q.anchorErr≤U) (large : (t:Rat)≤V)
    (ε0 : 0<ε) (big : pressureCut K ε≤N) (many : 3*G.edges.length+10≤N^K)
    (D : Bool → Int) (exactMean : ∀ s,expectedQuota E fm fp s=(D s:Rat))
    (parity : (D false + D true)%2=(E.debit false + E.debit true)%2)
    (budget : ε*V+1 ≤ (r:Rat)) (supply : (r:Rat)+ε*V < (t:Rat)/10) :
    ∃ J : EBook I G t, J.origin=E.origin ∧ J.side=E.side ∧ J.free=E.free ∧
      (∀ s,J.debit s=D s) ∧ PressureInput J w d l h (Q.price fm fp (ε*U) (ε*V) r) := by
  obtain ⟨J,o,s,f,e,c⟩ := select_pressure_words E n nu nv ⟨Rat.le_of_lt sc.d0,d1⟩
    hm hp pre small large ε0 big many D exactMean parity budget supply
  exact ⟨J,o,s,f,e,sc.w0,sc.d0,sc.l0,sc.h0,reuse_frozen_scores E P post read sc o s f,c⟩

end BHPT.PathCase.StageG
