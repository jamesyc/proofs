module
public import BHPT.PathChestKeepEdges

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {b j q n m g t k : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C b}
  {D : DBook A L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {E : EBook A (D.afterGraph P) t} {R : PaidOrdinaryAtoms E.roster.templates}
  {J : FProgram (hostOrder b) g n} {M : Fin j → List (Fin (hostOrder b))}

noncomputable def bridgeFor (D : DBook A L G j q)
    (P : PaidOrdinaryAtoms D.roster.templates) (mask : carries D P M)
    (i : Fin j) (z : Fin q) : BridgeE L D.pending M A.residual where
  key := (i,D.idx i z)
  listed := List.mem_map.mpr ⟨(i,z),DPair.mem_addresses _,rfl⟩
  arm := ⟨(D.route P i z false).lift D.sub,(D.route P i z true).lift D.sub,
    D.apart P i z⟩
  start := D.left_finish P i z
  finish := D.right_start P i z
  leftStored k := mask i _ (D.site_forbidden P i z false k)
  rightStored k := mask i _ (D.site_forbidden P i z true k)



variable {I : Earlier A G} {V : LongRows J A}

variable {a c : CropAddress C} {x : Fin (hostOrder b)} {e : Edge (hostOrder b)}

theorem bridge_record (mask : carries D P M) (i : Fin j) (z : Fin q) :
    RecordedAt I P R V M (pairedAddr D i z) := by
  apply length_cast (a:=pairedAddr D i z) (T := Staged.bridge (bridgeFor D P mask i z)) (D.eleven i z)
  constructor
  · exact .inl ⟨D.left_start P i z,D.right_finish P i z⟩
  · intro u e
    change some (.inl (i,D.idx i z)) = some u at e
    obtain rfl := Option.some.inj e
    exact ⟨z,rfl,rfl⟩
  · intro x hx
    refine .inr (.inl ⟨i,z,rfl,?_⟩)
    rcases hx with h|h
    · exact double_left h
    · exact double_right h
  · intro e h
    change e∈((D.route P i z false).lift D.sub).edges ++
      ((D.route P i z true).lift D.sub).edges at h
    rw [Run.lift_edges,Run.lift_edges] at h
    rcases List.mem_append.mp h with m|m
    · exact .inr (.inl ⟨i,z,false,rfl,m⟩)
    · exact .inr (.inl ⟨i,z,true,rfl,m⟩)

end BHPT.PathCase.StageG
