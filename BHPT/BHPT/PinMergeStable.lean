module
public import BHPT.PinMergeDynamic
public import BHPT.PinMergeTagged

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open PinColor Coins
variable {l r m : Nat}

def Share (e f : Line l r) : Prop := e.1=f.1 ∨ e.2=f.2

theorem share_iff (e f : Line l r) :
    Share e f ↔ ∃ u,touch u e ∧ touch u f := by
  constructor
  · rintro (a|b)
    · exact ⟨left e,left_touch e,.inl (congrArg Sum.inl a)⟩
    · exact ⟨right e,right_touch e,.inr (congrArg Sum.inr b)⟩
  · rintro ⟨u,a,b⟩
    rcases a with a|a <;> rcases b with b|b
    · exact .inl (Sum.inl.inj (a.symm.trans b))
    · exact False.elim (Sum.inl_ne_inr (a.symm.trans b))
    · exact False.elim (Sum.inr_ne_inl (a.symm.trans b))
    · exact .inr (Sum.inr.inj (a.symm.trans b))

def possibleClash (lines : Fin m→Line l r) (x y : Fin m) : Prop :=
  x≠y ∧ Share (lines x) (lines y)

/-- One full fixed label universe is used in every round of a merge
tree, including labels whose physical copy has already disappeared. -/
structure StableMatching (lines : Fin m→Line l r) where
  mask : Fin m→Bool
  true_disjoint : ∀ {x y},possibleClash lines x y→mask x=true→mask y=true→False

def withPrivateLine (lines : Fin m→Line l r) (active : Fin m→Bool) (x : Fin m) :
    Line (l+m) (r+m) :=
  if active x then (Fin.castAdd m (lines x).1,Fin.castAdd m (lines x).2)
  else (Fin.natAdd l x,Fin.natAdd r x)

theorem private_copies_share (lines : Fin m→Line l r) (active : Fin m→Bool)
    {x y : Fin m} (ne : x≠y) :
    Share (withPrivateLine lines active x) (withPrivateLine lines active y) ↔
      active x=true ∧ active y=true ∧ Share (lines x) (lines y) := by
  have castl (a b : Fin l) :
      Fin.castAdd m a=Fin.castAdd m b ↔ a=b :=
    ⟨fun h => Fin.ext (congrArg (fun x : Fin (l+m) => x.val) h),congrArg (Fin.castAdd m)⟩
  have castr (a b : Fin r) :
      Fin.castAdd m a=Fin.castAdd m b ↔ a=b :=
    ⟨fun h => Fin.ext (congrArg (fun x : Fin (r+m) => x.val) h),congrArg (Fin.castAdd m)⟩
  have priv (n : Nat) : Fin.natAdd n x≠Fin.natAdd n y := by
    intro e
    have h := congrArg Fin.val e
    change n+x.val=n+y.val at h
    exact ne (Fin.ext (by omega))
  have mixed (n : Nat) (a : Fin n) (b : Fin m) : Fin.castAdd m a≠Fin.natAdd n b := by
    intro e
    have h := congrArg Fin.val e
    change a.val=n+b.val at h
    have := a.isLt
    omega
  cases hx : active x <;> cases hy : active y
  · simp only [withPrivateLine,hx,hy,Bool.false_eq_true,ite_false,Share,priv,or_false,false_and]
  · simp only [withPrivateLine,hx,hy,Bool.false_eq_true,ite_false,ite_true,Share,
      Ne.symm (mixed _ _ _),or_false,false_and]
  · simp [withPrivateLine,hx,hy,Share,mixed]
  · simp only [withPrivateLine,hx,hy,ite_true,Share,castl,castr,true_and]

def joinedMask {lines : Fin m→Line l r} (A B : StableMatching lines) (x : Fin m) : Bool :=
  A.mask x || B.mask x

def stablePair {lines : Fin m→Line l r} (A B : StableMatching lines) :
    PairedLayers (l+m) (r+m) m where
  line := withPrivateLine lines (joinedMask A B)
  oldClass := B.mask
  opposite {x y} ne u hx hy e := by
    obtain ⟨ax,ay,clash⟩ := (private_copies_share lines (joinedMask A B) ne).mp
      ((share_iff _ _).mpr ⟨u,hx,hy⟩)
    have xy : possibleClash lines x y := ⟨ne,clash⟩
    cases c : B.mask x
    · have cy : B.mask y=false := e.symm.trans c
      have ax': A.mask x=true := by simpa only [joinedMask,c,Bool.or_false] using ax
      have ay': A.mask y=true := by simpa only [joinedMask,cy,Bool.or_false] using ay
      exact A.true_disjoint xy ax' ay'
    · exact B.true_disjoint xy c (e.symm.trans c)

theorem stable_clash {lines : Fin m→Line l r} (A B : StableMatching lines) {x y : Fin m} :
    (stablePair A B).clash x y ↔
      possibleClash lines x y ∧ joinedMask A B x=true ∧ joinedMask A B y=true := by
  constructor
  · intro k
    obtain ⟨ne,port⟩ := k
    have SH := (share_iff _ _).mpr port
    have t := (private_copies_share lines (joinedMask A B) ne).mp SH
    exact ⟨⟨ne,t.2.2⟩,t.1,t.2.1⟩
  · intro ⟨⟨ne,sh⟩,ax,ay⟩
    apply And.intro ne
    exact (share_iff _ _).mp ((private_copies_share lines (joinedMask A B) ne).mpr ⟨ax,ay,sh⟩)

noncomputable def stableMerge {lines : Fin m→Line l r} (A B : StableMatching lines)
    (keep fair : Fin m→Bool) (d : Nat) : StableMatching lines where
  mask := fun x => joinedMask A B x && selected (stablePair A B) keep fair x d
  true_disjoint {x y} cl hx hy := by
    have a := Bool.and_eq_true_iff.mp hx
    have b := Bool.and_eq_true_iff.mp hy
    exact selected_legal (stablePair A B) keep fair d ((stable_clash A B).mpr ⟨cl,a.1,b.1⟩) a.2 b.2

theorem stable_merge_subset {lines : Fin m→Line l r} (A B : StableMatching lines)
    (keep fair : Fin m→Bool) (d : Nat) {x : Fin m} (h : (stableMerge A B keep fair d).mask x=true) :
    joinedMask A B x=true := (Bool.and_eq_true_iff.mp h).1

noncomputable def stableTagged {lines : Fin m→Line l r} (A B : StableMatching lines)
    (ω : MergeAddress m→Bool) (d : Nat) : StableMatching lines :=
  stableMerge A B (ω ∘ Sum.inl) (ω ∘ Sum.inr) d

theorem stable_merge_conditional_mean {lines : Fin m→Line l r} (A B : StableMatching lines)
    (s : Rat) (d : Nat) (x : Fin m) :
    expectation (taggedProb s) (mergeAddresses m)
      (fun ω => indicator ((stableTagged A B ω d).mask x))=
      indicator (joinedMask A B x)*mergeProbability (stablePair A B) s x d := by
  cases h : joinedMask A B x
  · simp only [stableTagged,stableMerge,h,Bool.false_and]
    change expectation (taggedProb s) (mergeAddresses m) (fun _ => 0)=
      0*mergeProbability (stablePair A B) s x d
    rw [exp_const,Rat.zero_mul]
  · have eq : (fun ω => indicator ((stableTagged A B ω d).mask x))=taggedSelect (stablePair A B) x d := by
      funext ω
      simp only [stableTagged,stableMerge,h,Bool.true_and,taggedSelect]
    rw [eq,tagged_merge_probability]
    change _=1*_
    rw [Rat.one_mul]

end BHPT.AtomPrep.PinMerge
