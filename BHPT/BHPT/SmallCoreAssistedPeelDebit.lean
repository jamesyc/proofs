module
public import BHPT.SmallCoreAssistedPeel
public import BHPT.SmallCoreAssistedReplay

@[expose] public section

namespace BHPT.SmallCore.Assisted
namespace PeelRun

variable {F : Fin w→Tree} {P L Z : List (Fin w)} {D : List (Edge w)}
variable (R : PeelRun F P L Z D)

private theorem both (e : Edge w) {x y : Fin w}
    (a : endpoint e x) (b : endpoint e y) (ne : x≠y) :
    (e.low=x ∧ e.high=y) ∨ (e.high=x ∧ e.low=y) := by
  unfold endpoint at a b
  grind

private theorem same {e f : Edge w} {x y : Fin w}
    (a : endpoint e x) (b : endpoint e y)
    (c : endpoint f x) (d : endpoint f y) (ne : x≠y) : e=f := by
  have E := both e a b ne
  have F := both f c d ne
  have l (a : Edge w) := a.property
  rcases E with ⟨lo,hi⟩|⟨hi,lo⟩ <;> rcases F with ⟨fL,fH⟩|⟨fH,fL⟩
  · exact Subtype.ext (Prod.ext (lo.trans fL.symm) (hi.trans fH.symm))
  · have e' := l e; have f' := l f
    change e.low.val<e.high.val at e'
    change f.low.val<f.high.val at f'
    rw [lo,hi] at e'; rw [fL,fH] at f'; omega
  · have e' := l e; have f' := l f
    change e.low.val<e.high.val at e'
    change f.low.val<f.high.val at f'
    rw [lo,hi] at e'; rw [fL,fH] at f'; omega
  · exact Subtype.ext (Prod.ext (lo.trans fL.symm) (hi.trans fH.symm))

include R
/-- Physically paid edges are exactly the complete-panel edges incident
to an exceptional label already removed. This characterizes every paid
edge, not just its endpoints' degrees. -/
theorem debit_spec (nd : (L++P).Nodup) (e : Edge w) :
    e∈D ↔ e.low∈L++P ∧ e.high∈L++P ∧ ¬(e.low∈Z++P ∧ e.high∈Z++P) := by
  induction R with
  | stop =>
    simp only [List.not_mem_nil, false_iff]
    grind
  | @remove L Z D x hx S hu R ih =>
    have lND := (List.nodup_append.mp nd).1
    have sub : L.erase x++P⊆L++P :=
      fun _ h => (List.mem_append.mp h).elim
        (fun a => List.mem_append_left _ (List.erase_subset a)) (List.mem_append_right _)
    have nextND : (L.erase x++P).Nodup := nd.sublist (List.erase_sublist.append_right P)
    have hZ : Z++P⊆L.erase x++P :=
      fun _ h => (List.mem_append.mp h).elim
        (fun a => List.mem_append_left _ (R.remain a)) (List.mem_append_right _)
    have xd : x∉L.erase x++P := by
      intro p
      rcases List.mem_append.mp p with p|p
      · exact (lND.mem_erase_iff.mp p).1 rfl
      · exact (List.nodup_append.mp nd).2.2 x hx x p rfl
    have strip (a : Fin w) (ha : a∈L++P) (neq : a≠x) : a∈L.erase x++P :=
      (List.mem_append.mp ha).elim (fun h => List.mem_append_left _ ((lND.mem_erase_iff).mpr ⟨neq,h⟩))
        (List.mem_append_right _)
    constructor
    · intro h
      rcases List.mem_append.mp h with h|h
      · obtain ⟨ex,y,hy,ey⟩ := S.atOwner e h
        have ne : x≠y := fun eq => xd (eq ▸ hy)
        have X := List.mem_append_left P hx
        have Y := sub hy
        have loss : x∉Z++P := fun a => xd (hZ a)
        rcases both e ex ey ne with ⟨a,b⟩|⟨b,a⟩ <;> simp_all
      · obtain ⟨a,b,c⟩ := (ih nextND).mp h
        exact ⟨sub a,sub b,c⟩
    · rintro ⟨alo,ahi,kill⟩
      by_cases left : e.low=x
      · have yh := strip _ ahi (fun eq => e.low_ne_high (left.trans eq.symm))
        obtain ⟨f,paid,fx,fy⟩ := S.paidHead _ yh
        have ex : endpoint e x := .inl left.symm
        exact List.mem_append_left _ ((same ex (.inr rfl) fx fy
          (fun eq => e.low_ne_high (left.trans eq))) ▸ paid)
      · by_cases right : e.high=x
        · have yh := strip _ alo left
          obtain ⟨f,paid,fx,fy⟩ := S.paidHead _ yh
          have ex : endpoint e x := .inr right.symm
          exact List.mem_append_left _ ((same ex (.inl rfl) fx fy
            (fun eq => e.low_ne_high (eq.symm.trans right.symm))) ▸ paid)
        · exact List.mem_append_right _ ((ih nextND).mpr ⟨strip _ alo left,strip _ ahi right,kill⟩)

theorem debit_distinct (nd : (L++P).Nodup) : D.Nodup := by
  induction R with
  | stop => exact List.nodup_nil
  | @remove L Z D x hx S hu R ih =>
    have nd' : (L.erase x++P).Nodup := nd.sublist (List.erase_sublist.append_right P)
    refine List.nodup_append.mpr ⟨S.distinct,ih nd',?_⟩
    intro e he f hf eq
    subst f
    have ex := (S.atOwner e he).1
    have parts := (R.debit_spec nd' e).mp hf
    have xd : x∉L.erase x++P := by
      intro p
      rcases List.mem_append.mp p with p|p
      · exact ((List.nodup_append.mp nd).1.mem_erase_iff.mp p).1 rfl
      · exact (List.nodup_append.mp nd).2.2 x hx x p rfl
    exact xd (ex.elim (fun h => h ▸ parts.1) (fun h => h ▸ parts.2.1))

/-- After debiting the exact peel from its clique panel, the residual
is the clique on the unpeeled labels and passive hosts. -/
theorem residual_edges (nd : (L++P).Nodup) (e : Edge w) :
    e∈(debitForest (cliqueZone (L++P)) D).edges ↔ e∈(cliqueZone (Z++P)).edges := by
  have weak : Z++P⊆L++P :=
    fun _ h => (List.mem_append.mp h).elim
      (fun a => List.mem_append_left _ (R.remain a)) (List.mem_append_right _)
  rw [mem_debitForest,R.debit_spec nd]
  simp only [cliqueZone,Graph.mem_induce]
  grind

end PeelRun
end BHPT.SmallCore.Assisted
