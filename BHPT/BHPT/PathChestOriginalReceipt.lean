module
public import BHPT.PathChestRepresentatives

@[expose] public section

namespace BHPT.PathCase.StageG
variable {b j r g n t W N k : Nat} {L : SideLayout b}
  {G H : Graph (hostOrder b)} {S : List (Fin j × Fin b)}
  {M : Fin j → List (Fin (hostOrder b))} {J : FProgram (hostOrder b) g n}

variable {m : Nat} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C b}

namespace EFrame
variable (K : EFrame J L S M G A) (q : J.FReceipt G L S M) (R : q.terminal.PaidRuns)

theorem named (i : Fin m) (a : Fin (C i).count) :
    ∃ D : Run A.residual ((C i).kind a).length,
      D.site 0 = A.image i (((C i).request a).site 0) ∧
      D.site (Fin.last ((C i).kind a).length) =
        A.image i (((C i).request a).site (Fin.last ((C i).kind a).length)) ∧
      Staged.Covers q R (K.route i a) D :=
  Staged.represent q R K.sub (K.route i a) _ _ (K.ends i a)

noncomputable def assemble : PaidCrops A where
  runs i a := Classical.choose (K.named q R i a)
  first i a := (Classical.choose_spec (K.named q R i a)).1
  last i a := (Classical.choose_spec (K.named q R i a)).2.1
  new_old i a t x pos small hx e := by
    have data := (Classical.choose_spec (K.named q R i a)).2.2
    rcases data.site _ ⟨t,pos,small,e⟩ with h|⟨u,eq,h⟩
    · exact K.fixed_old i a x hx h
    · exact newSite_fresh q R h (K.blocked_old i a u x eq hx)
  new_new i a c t u ac t0 t1 u0 u1 e := by
    let y := (Classical.choose (K.named q R i c)).site u
    have p := (Classical.choose_spec (K.named q R i a)).2.2.site y ⟨t,t0,t1,e⟩
    have w := (Classical.choose_spec (K.named q R i c)).2.2.site y ⟨u,u0,u1,rfl⟩
    rcases p with h|⟨f,s,h⟩ <;> rcases w with k|⟨l,v,k⟩
    · exact K.fixed_new i a c y ac h k
    · exact newSite_fresh q R k (K.blocked_new i c a l y v h)
    · exact newSite_fresh q R h (K.blocked_new i a c f y s k)
    · have d := newSite_unique q R (K.coherent i a c f l s v) h k
      subst l
      have full := K.distinct ⟨i,a⟩ ⟨i,c⟩ f s v
      exact ac (eq_of_heq (Sigma.mk.inj full).2)
  separateEdges a c ac x y e := by
    let edge := (Classical.choose (K.named q R c.1 c.2)).edge y
    have p := (Classical.choose_spec (K.named q R a.1 a.2)).2.2.edge edge
      (List.mem_map.mpr ⟨x,List.mem_finRange _,e⟩)
    have w := (Classical.choose_spec (K.named q R c.1 c.2)).2.2.edge edge
      (List.mem_map.mpr ⟨y,List.mem_finRange _,rfl⟩)
    rcases p with h|⟨f,s,h⟩ <;> rcases w with k|⟨l,v,k⟩
    · exact K.apart a c edge ac h k
    · exact K.untouched _ _ edge h (newEdge_used q R k)
    · exact K.untouched _ _ edge k (newEdge_used q R h)
    · have d := newEdge_unique q R h k
      subst l
      exact ac (K.distinct a c f s v)

end EFrame

end BHPT.PathCase.StageG
