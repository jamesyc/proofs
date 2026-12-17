module
public import BHPT.SmallCoreHeavySeedMass
public import BHPT.SmallCoreBlockClassPartition

@[expose] public section

/-! Compile a homogeneous concrete block without renaming or replacing
any guest. The finite order bound pays for every possible heavy rank
count, before seeing a roster or a placement. -/
namespace BHPT.SmallCore.Heavy
open SafePairs BlockEligibility DiffuseOwner SampleSchedule.Plan
variable {F : Family b} {n Q T R : Nat} {δ : Rat}

structure ConcentratedBlock (F : Family b) (n T R : Nat) where
  r : Nat
  data : ClassData F n R r
  fits : 2^r≤b
  cores : ∀ i,(F i).coreCount≤T

namespace ConcentratedBlock
variable (D : ConcentratedBlock F n T R) (p : BlockParameters b n Q T R δ)

noncomputable def source : Source F T R := D.data.toSource p D.fits D.cores

theorem seed_primary_home (i : Fin b) :
    ∃ u∈(D.source p).seed.live i,((D.source p).seed.placement i).image u=i := by
  obtain ⟨pos,_⟩ := Raw.primary_greater F (BlockClass.theta R) n D.r D.data.count i
    (precision R) (ClassData.theta_le_rho p) (D.data.concentrated i)
  let j : Fin D.r := ⟨0,pos⟩
  refine ⟨D.data.heavyRoster.site i j,?_,?_⟩
  · change D.data.heavyRoster.site i j∈(D.data.heavyRoster.initial D.fits).live i
    rw [Roster.initial_live]
    exact List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
  · exact Raw.primary_home F (BlockClass.theta R) n D.r D.data.count D.fits i pos

end ConcentratedBlock

theorem compile_homogeneous (p : BlockParameters b n Q T R δ)
    (cut : heavyBlockCutoff Q (BlockClass.maxRank R)≤n)
    (key : BlockClass.Code) (same : ∀ i,BlockClass.code F R n i=key)
    (lo : ∀ i,(n:Rat)/2≤((F i).size:Rat))
    (hi : ∀ i,(F i).size≤2*n)
    (cores : ∀ i,(F i).coreCount≤T) :
    (∀ i,sizeClass F (precision R) n i=key.sizeBin) ∧
    ((∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤precision R*(n:Rat)) ∨
      Nonempty (ConcentratedBlock F n T R)) := by
  obtain ⟨size,split⟩ := BlockClass.same_code_profiles F R n key same
  refine ⟨size,?_⟩
  rcases split with diffuse|⟨r,count,rich,bins⟩
  · exact Or.inl diffuse
  let D : ClassData F n R r := ⟨count,key.sizeBin,size,bins,rich,lo,hi⟩
  have n4 := p.bounds.2.2.2.2
  have b0 : 0<b := by
    have h := p.bounds.2.2.1
    have g := p.big
    omega
  have R0 : 0<R := by have h:=p.big;omega
  have Q0 : 0<Q := Nat.lt_of_lt_of_le R0 p.groups
  let i : Fin b := ⟨0,b0⟩
  have rankCap := D.rank_cap (by omega : 0<n) R0 i (D.enough n4 i)
  have pow := Nat.pow_le_pow_right (by decide : 0<2) rankCap
  have fit : 2^r≤b := p.shape.symm ▸ Nat.le_trans pow (heavyBlock_present _ _ _ Q0 cut)
  exact Or.inr ⟨⟨r,D,fit,cores⟩⟩

/-- Original IDs are retained by the family restriction. The observed
large pile at a single member rules out the diffuse branch. -/
theorem compile_original_concentrated {m : Nat} (G : Family m) (L : List (Fin m))
    (len : L.length=b) (p : BlockParameters b n Q T R δ)
    (cut : heavyBlockCutoff Q (BlockClass.maxRank R)≤n)
    (key : BlockClass.Code) (same : ∀ i∈L,BlockClass.code G R n i=key)
    (lo : ∀ i∈L,(n:Rat)/2≤((G i).size:Rat))
    (hi : ∀ i∈L,(G i).size≤2*n)
    (cores : ∀ i∈L,(G i).coreCount≤T)
    (ref : Fin m) (member : ref∈L)
    (rich : ∃ u∈(G ref).coreLabels,precision R*(n:Rat)<(tipCount (G ref) u:Rat)) :
    Nonempty (ConcentratedBlock (BlockClass.originalBlock G L len) n T R) := by
  let H := BlockClass.originalBlock G L len
  have eq (i : Fin b) : BlockClass.code H R n i=key := same _ (List.get_mem _ _)
  obtain ⟨_,split⟩ := compile_homogeneous (F:=H) p cut key eq
    (fun _ => lo _ (List.get_mem _ _)) (fun _ => hi _ (List.get_mem _ _))
    (fun _ => cores _ (List.get_mem _ _))
  rcases split with diffuse|conc
  · obtain ⟨j,hj⟩ := List.mem_iff_get.mp member
    let i : Fin b := j.cast len
    have e : H i=G ref := by
      have jEq : Fin.cast len.symm i=j := Fin.ext rfl
      change G (L.get (Fin.cast len.symm i))=G ref
      rw [jEq,hj]
    obtain ⟨u,um,wide⟩ := rich
    revert u
    rw [←e]
    intro u um wide
    exact False.elim ((Rat.not_lt.mpr (diffuse i u um)) wide)
  · exact conc

end BHPT.SmallCore.Heavy
