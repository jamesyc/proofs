module
public import BHPT.PathChestActualCases

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {b j q n m g t k : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C b}
  {D : DBook A L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {E : EBook A (D.afterGraph P) t} {R : PaidOrdinaryAtoms E.roster.templates}
  {J : FProgram (hostOrder b) g n} {M : Fin j → List (Fin (hostOrder b))}


variable {I : Earlier A G} {V : LongRows J A}

/-- The pre-F ledger, made from the actual paid ordinary atoms.
No stage-D/E site can be charged again against the G: three-edge
or F: eleven-edge requests. -/
noncomputable def join_books (s : Bindings I D E V) (mask : carries D P M)
    (R : PaidOrdinaryAtoms E.roster.templates) :
    EFrame J L D.pending M (E.after R) A where
  sub := fun _ h => E.sub (Hall.mem_without.mp h).1
  route i z := Classical.choose (record_each (R:=R) s mask ⟨i,z⟩)
  ends i z := (Classical.choose_spec (record_each (R:=R) s mask ⟨i,z⟩)).endpoints
  coherent i a c u w h k := planned_same (a:=⟨i,a⟩) (c:=⟨i,c⟩) s rfl
    ((Classical.choose_spec (record_each (R:=R) s mask _)).job u h)
    ((Classical.choose_spec (record_each (R:=R) s mask _)).job w k)
  distinct a c u h k := planned_unique
    ((Classical.choose_spec (record_each (R:=R) s mask a)).job u h)
    ((Classical.choose_spec (record_each (R:=R) s mask c)).job u k)
  fixed_old i z x ext hit := debitedSite_out
    ((Classical.choose_spec (record_each (R:=R) s mask ⟨i,z⟩)).site _ hit) ext rfl
  fixed_new i a c x ne h k := by
    have eq := debitedSite_unique s (a:=⟨i,a⟩) (c:=⟨i,c⟩) rfl
      ((Classical.choose_spec (record_each (R:=R) s mask _)).site x h)
      ((Classical.choose_spec (record_each (R:=R) s mask _)).site x k)
    exact ne (eq_of_heq (Sigma.mk.inj eq).2)
  blocked_old i a u x key ext := planned_old mask
    ((Classical.choose_spec (record_each (R:=R) s mask ⟨i,a⟩)).job u key) ext
  blocked_new i a c u x key hit := planned_new (a:=⟨i,a⟩) (c:=⟨i,c⟩) s mask rfl
    ((Classical.choose_spec (record_each (R:=R) s mask _)).job u key)
    ((Classical.choose_spec (record_each (R:=R) s mask _)).site x hit)
  apart a c e ne h k := ne (debitedEdge_unique
    ((Classical.choose_spec (record_each (R:=R) s mask a)).edge e h)
    ((Classical.choose_spec (record_each (R:=R) s mask c)).edge e k))
  untouched i a e h := debitedEdge_absent
    ((Classical.choose_spec (record_each (R:=R) s mask ⟨i,a⟩)).edge e h)

end BHPT.PathCase.StageG
