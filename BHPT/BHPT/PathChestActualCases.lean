module
public import BHPT.PathChestActualBridge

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

variable {a c : CropAddress C} {x : Fin (hostOrder b)} {e : Edge (hostOrder b)}

theorem seven_record (i : Fin t) :
    RecordedAt I P R V M (E.origin i) := by
  let T : Staged J L D.pending M A.residual 7 := .retained ((E.installed R i).lift E.sub)
  apply length_cast (T := T) (E.seven i)
  constructor
  · exact .inl ⟨E.roster.paid_start R i,E.roster.paid_stop R i⟩
  · intro u eq
    cases eq
  · exact fun _ m => .inr (.inr ⟨i,rfl,m⟩)
  · intro e h
    change e∈((E.installed R i).lift E.sub).edges at h
    rw [Run.lift_edges] at h
    exact .inr (.inr ⟨i,rfl,h⟩)

theorem long_record (i : Fin n) : RecordedAt I P R V M (V.addr i) := by
  apply length_cast (T := Staged.long i) (V.eleven i)
  constructor
  · exact V.ends i
  · intro u e
    change some (.inr i) = some u at e
    obtain rfl := Option.some.inj e
    rfl
  · exact fun _ h => False.elim h
  · exact fun _ h => False.elim (List.not_mem_nil h)

theorem record_each (s : Bindings I D E V) (mask : carries D P M)
    (a : CropAddress C) : RecordedAt I P R V M a := by
  rcases s.cover a with h|⟨i,z,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
  · refine ⟨.retained (I.run a h),I.ends a h,?_,fun _ m => .inl ⟨h,m⟩,
      fun _ m => .inl ⟨h,m⟩⟩
    intro u e
    cases e
  · exact bridge_record mask i z
  · exact seven_record i
  · exact long_record i

end BHPT.PathCase.StageG
