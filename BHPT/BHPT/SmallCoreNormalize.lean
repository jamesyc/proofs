module
public import BHPT.SmallCoreStream
public import BHPT.SmallCoreStock

@[expose] public section

/-! Full finite C normalization: keep one pending small guest. If a
second appears, merge the two through core sites, leaving all
other guests untouched. The output carries a literal refinement
of every original edge occurrence. -/
namespace BHPT.SmallCore

theorem prepend_mass (T : Tree) (F : Family m) (val : Tree→Nat) :
    Series (fun i => val (prependGuest T F i)) = val T+Series (fun i => val (F i)) :=
  series_succ _

theorem prepend_edges (T : Tree) (F : Family m) :
    totalEdges (prependGuest T F)=T.size+totalEdges F :=
  prepend_mass T F Tree.size

theorem prepend_core (T : Tree) (F : Family m) :
    coreStock (prependGuest T F)=T.coreExcess+coreStock F :=
  prepend_mass T F Tree.coreExcess

structure Normalized (F : Family m) (n : Nat) (P : Tree→Prop) where
  count : Nat
  family : Family count
  restore : Refinement F family
  bounded : ∀ i, (family i).size≤n
  property : ∀ i, P (family i)
  edgeMass : totalEdges family=totalEdges F
  coreMass : coreStock family=coreStock F
  atMostOneShort : ∀ {i j}, (family i).size≤n/2 → (family j).size≤n/2 → i=j

def MergeClosed (P : Tree→Prop) : Prop :=
  ∀ T U a b, CoreSite T a → CoreSite U b → P T → P U → P (wedgeTree T U a b)

theorem normalize (F : Family m) (n : Nat) {P : Tree→Prop} (closed : MergeClosed P)
    (bounded : ∀ i, (F i).size≤n) (good : ∀ i, P (F i)) :
    Nonempty (Normalized F n P) := by
  induction m with
  | zero =>
    refine ⟨⟨0,F,Refinement.refl F,bounded,good,rfl,rfl,?_⟩⟩
    intro i
    exact Fin.elim0 i
  | succ m ih =>
    let T := F 0
    let tail : Family m := fun i => F i.succ
    have eqF : prependGuest T tail = F := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    obtain ⟨rest⟩ := ih tail (fun i => bounded i.succ) (fun i => good i.succ)
    let G := rest.family
    have headFit : T.size≤n := bounded 0
    have headP : P T := good 0
    by_cases both : T.size≤n/2 ∧ ∃ j, (G j).size≤n/2
    · obtain ⟨short, j, small⟩ := both
      obtain ⟨a,asite⟩ := core_site_exists T
      obtain ⟨b,bsite⟩ := core_site_exists (G j)
      let W := wedgeTree T (G j) a b
      let H := absorbFirst T G j a b
      have exactSize : W.size=T.size+(G j).size := wedge_size _ _ _ _
      have siteStock : W.coreExcess=T.coreExcess+(G j).coreExcess :=
        core_excess_wedge _ _ _ _ asite bsite
      have sumFit : W.size≤n := by omega
      have newP : P W := closed _ _ _ _ asite bsite headP (rest.property j)
      have same : H j=W := replace_same G j W
      have unchanged {i : Fin rest.count} (ne : i≠j) : H i=G i :=
        replace_other G W ne
      have original : Refinement (prependGuest T tail) H :=
        (rest.restore.keepFirst T).trans (absorb_refinement T G j a b)
      refine ⟨⟨rest.count,H,eqF ▸ original,?_,?_,?_,?_,?_⟩⟩
      · intro i
        by_cases h : i=j
        · rw [h,same]
          exact sumFit
        · rw [unchanged h]
          exact rest.bounded i
      · intro i
        by_cases h : i=j
        · rw [h,same]
          exact newP
        · rw [unchanged h]
          exact rest.property i
      · have h := replace_sum G j W Tree.size T.size exactSize
        change totalEdges H=T.size+totalEdges G at h
        rw [← eqF,h,prepend_edges]
        exact congrArg (fun s => T.size+s) rest.edgeMass
      · have h := replace_sum G j W Tree.coreExcess T.coreExcess siteStock
        change coreStock H=T.coreExcess+coreStock G at h
        rw [← eqF,h,prepend_core]
        exact congrArg (fun s => T.coreExcess+s) rest.coreMass
      · have only (i : Fin rest.count) (h : (H i).size≤n/2) : i=j := by
          by_cases eq : i=j
          · exact eq
          · rw [unchanged eq] at h
            exact rest.atMostOneShort h small
        intro i i' hi hi'
        exact (only i hi).trans (only i' hi').symm
    · let H := prependGuest T G
      have original : Refinement (prependGuest T tail) H := rest.restore.keepFirst T
      refine ⟨⟨rest.count+1,H,eqF ▸ original,?_,?_,?_,?_,?_⟩⟩
      · intro i
        exact Fin.cases headFit rest.bounded i
      · intro i
        exact Fin.cases headP rest.property i
      · rw [← eqF]
        change totalEdges (prependGuest T G) = _
        rw [prepend_edges,prepend_edges]
        exact congrArg (fun s => T.size+s) rest.edgeMass
      · rw [← eqF]
        change coreStock (prependGuest T G) = _
        rw [prepend_core,prepend_core]
        exact congrArg (fun s => T.coreExcess+s) rest.coreMass
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · intro _ _
          rfl
        · intro h h'
          exact False.elim (both ⟨h,j',h'⟩)
        · intro h h'
          exact False.elim (both ⟨h',i',h⟩)
        · intro h h'
          exact congrArg Fin.succ (rest.atMostOneShort h h')

theorem active_merge_closed (c : Nat) : MergeClosed (fun T => c*T.coreExcess≤T.size) := by
  intro T U a b asite bsite ht hu
  rw [wedge_size,core_excess_wedge _ _ _ _ asite bsite,Nat.mul_add]
  omega

/-- The active class keeps its per-guest relative core bound. -/
theorem normalize_active (F : Family m) (n c : Nat) (bounded : ∀ i, (F i).size≤n)
    (active : ∀ i, c*(F i).coreExcess≤(F i).size) :
    Nonempty (Normalized F n (fun T => c*T.coreExcess≤T.size)) :=
  normalize F n (active_merge_closed c) bounded active

/-- For the unrestricted class, the same operation makes all but
one guest exceed half the budget, with exact edge mass and without
assuming any degree or tree shape. -/
theorem normalize_unrestricted (F : Family m) (n : Nat) (bounded : ∀ i, (F i).size≤n) :
    Nonempty (Normalized F n (fun _ => True)) :=
  normalize F n (fun _ _ _ _ _ _ _ _ => True.intro) bounded (fun _ => True.intro)

end BHPT.SmallCore
