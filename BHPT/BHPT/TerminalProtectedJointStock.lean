module
public import BHPT.TerminalProtectedJoint
public import BHPT.AtomRosterPinGuards

@[expose] public section

namespace BHPT.TerminalMoments
open Binary Coins Nibble AtomPrep.PinMerge PathCase
variable {v g : Nat}

/-- Only the two slots this row actually reads need to survive
potential deletions. A requirement about every other guest would
not follow from the two measured per-guest exclusion lists. -/
theorem protected_mask_after_pair_repair (ω : Address v g→Bool) (R : Graph v)
    (allow : Fin g×Fin v→Bool) (y : Fin v) (i j : Fin g)
    (Z D : List (CleanMaskTip y)) (nd : Z.Nodup)
    (keepEdge : ∀ z∈Z,z∉D→ω (.inl (Edge.ofDistinct y z.val z.property.symm))=true→
      (Edge.ofDistinct y z.val z.property.symm)∈R.edges)
    (keepSlot : ∀ z∈Z,z∉D→∀ a : Fin g,a=i∨a=j→ω (.inr (a,z.val))=true→allow (a,z.val)=true) :
    scoreOf (protectedMaskTerms y i j Z) ω≤(D.length:Rat)+((commonTags R allow y i j).length:Rat) := by
  let S := Z.filter (fun z => (maskCoordinates y i j z).all ω && decide (z∉D))
  have part : (S.map Subtype.val).Nodup :=
    nodup_key_of_injective_on _ _ (nd.filter _) (fun _ _ h => Subtype.ext h)
  have size := List.Nodup.length_le_of_subset
    (l₂ := (commonTags R allow y i j).map (fun e => e.arc.2)) part (by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
      have test := List.mem_filter.mp hu
      have e := Bool.and_eq_true_iff.mp test.2
      have d := of_decide_eq_true e.2
      have all := List.all_eq_true.mp e.1
      have h1 : (Sum.inl (Edge.ofDistinct y u.val u.property.symm) : Address v g)∈maskCoordinates y i j u := by
        simp [maskCoordinates]
      have h2 : (Sum.inr (i,u.val) : Address v g)∈maskCoordinates y i j u := by
        simp [maskCoordinates]
      have h3 : (Sum.inr (j,u.val) : Address v g)∈maskCoordinates y i j u := by
        by_cases ij : i=j <;> simp [maskCoordinates,ij]
      obtain ⟨tag,ht,eq⟩ := neighbor_tag_exact.mp
        (physical_address_adj R y u.val u.property.symm (keepEdge u test.1 d (all _ h1)))
      have ai := keepSlot u test.1 d i (.inl rfl) (all _ h2)
      have aj := keepSlot u test.1 d j (.inr rfl) (all _ h3)
      refine List.mem_map.mpr ⟨tag,List.mem_filter.mpr ⟨ht,?_⟩,eq⟩
      rw [eq,ai,aj]
      rfl)
  simp only [List.length_map] at size
  calc
    _ ≤ (D.length:Rat)+(S.length:Rat) := by
      simpa only [S,protectedMaskTerms] using coordinate_score_survives (maskCoordinates y i j) Z D nd ω
    _ ≤ _ := Rat.add_le_add_left.mpr (Rat.natCast_le_natCast.mpr size)

private theorem debited_tips {β : Type} (L : List β) (f : β→Fin v)
    (inj : ∀ x y,f x=f y→x=y) (nd : L.Nodup) (B : List (Fin v)) :
    ((L.filter fun z => decide (f z∈B)).length)≤B.length := by
  let A := L.filter fun z => decide (f z∈B)
  have h : (A.map f).Nodup := List.pairwise_map.mpr ((nd.filter _).imp (fun ne eq => ne (inj _ _ eq)))
  have s := List.Nodup.length_le_of_subset h (l₂:=B) (by
    intro x hx
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp hx
    exact of_decide_eq_true (List.mem_filter.mp m).2)
  simpa only [A,List.length_map] using s

/-- Physical protection and guest-slot protection from the very same
keep tape. The only possible losses are metered old physical
incidences and genuinely unavailable guest slots. -/
structure ProtectedSurvival (keep : NativePort v g→Bool) (R : Graph v) (allow : Fin g×Fin v→Bool) where
  old : List (Edge v)
  masked : Fin g→List (Fin v)
  edge : ∀ e,keep (physicalPort e)=false→e∉old→e∈R.edges
  slot : ∀ i y,keep (guestSlotPort i y)=false→y∉masked i→allow (i,y)=true

namespace ProtectedSurvival
variable {keep : NativePort v g→Bool} {G : Graph v} {allow : Fin g×Fin v→Bool}
variable (S : ProtectedSurvival keep G allow) {w : RawThin.Address v g→Bool}
/-- A proper terminal reserve still contains every protected, unpaid
slot if its literal painter assigns the pre-paid terminal color. -/
def restrict (M : Fin g×Fin v→Bool)
    (stock : ∀ i y,keep (guestSlotPort i y)=false→M (i,y)=true) :
    ProtectedSurvival keep G (fun a => M a && allow a) :=
  ⟨S.old,S.masked,S.edge,fun i y b h => Bool.and_eq_true_iff.mpr ⟨stock i y b,S.slot i y b h⟩⟩

variable (same : RawThin.realKeep w=keep)

include same in
theorem paid_path_bound (y x : Fin v) :
    scoreOf (protectedPathTerms y x (cleanPathTips y x)) (RawThin.raw w)≤
      ((oldNeighbors S.old y).length:Rat)+((oldNeighbors S.old x).length:Rat)+
      ((retainedNeighbors G y x).length:Rat) := by
  let B := oldNeighbors S.old y++oldNeighbors S.old x
  let Z := cleanPathTips y x
  let D := Z.filter (fun z => decide (z.val∈B))
  have bill := debited_tips Z Subtype.val (fun _ _ => Subtype.ext) (clean_path_nd y x) B
  have h := protected_path_after_repair (RawThin.raw w) G y x Z D (clean_path_nd y x)
    (fun z m hz e em ek => by
      have n : z.val∉B := fun p => hz (List.mem_filter.mpr ⟨m,decide_eq_true p⟩)
      apply S.edge e
      · have ep := RawThin.physical_real (g:=g) w e
        rw [same] at ep
        rw [ep] at ek
        simpa only [Bool.not_eq_true'] using ek
      · intro used
        apply n
        simp only [pathCoordinates,List.mem_cons,List.not_mem_nil,or_false] at em
        rcases em with p|p
        · have q := old_neighbors_cover S.old y z.val z.property.1.symm ((Sum.inl.inj p) ▸ used)
          exact List.mem_append_left _ q
        · have q := old_neighbors_cover S.old x z.val z.property.2.symm ((Sum.inl.inj p) ▸ used)
          exact List.mem_append_right _ q)
  have f := Rat.natCast_le_natCast.mpr bill
  simp only [B,List.length_append,Rat.natCast_add] at f
  exact Rat.le_trans h (Rat.add_le_add_right.mpr f)

include same in
theorem paid_mask_bound (y : Fin v) (i j : Fin g) :
    scoreOf (protectedMaskTerms y i j (cleanMaskTips y)) (RawThin.raw w)≤
      ((oldNeighbors S.old y).length:Rat)+((S.masked i).length:Rat)+((S.masked j).length:Rat)+
      ((commonTags G allow y i j).length:Rat) := by
  let B := oldNeighbors S.old y++S.masked i++S.masked j
  let Z := cleanMaskTips y
  let D := Z.filter (fun z => decide (z.val∈B))
  have bill := debited_tips Z Subtype.val (fun _ _ => Subtype.ext) (clean_mask_nd y) B
  have absent (z : CleanMaskTip y) (m : z∈Z) (h : z∉D) : z.val∉B :=
    fun p => h (List.mem_filter.mpr ⟨m,decide_eq_true p⟩)
  have h := protected_mask_after_pair_repair (RawThin.raw w) G allow y i j Z D (clean_mask_nd y)
    (fun z m hz ek => by
      apply S.edge
      · have he := RawThin.physical_real (g:=g) w (Edge.ofDistinct y z.val z.property.symm)
        rw [same] at he
        rw [he] at ek
        simpa only [Bool.not_eq_true'] using ek
      · intro used
        exact absent z m hz (List.mem_append_left _ (List.mem_append_left _
          (old_neighbors_cover S.old y _ z.property.symm used))))
    (fun z m hz a aj ek => by
      apply S.slot
      · rw [←same]
        exact RawThin.slot_real w a z.val ek
      · intro used
        apply absent z m hz
        rcases aj with eq|eq
        · exact List.mem_append_left _ (List.mem_append_right _ (eq ▸ used))
        · exact List.mem_append_right _ (eq ▸ used))
  have f := Rat.natCast_le_natCast.mpr bill
  simp only [B,List.length_append,Rat.natCast_add] at f
  exact Rat.le_trans h (Rat.add_le_add_right.mpr f)

end ProtectedSurvival

/-- The two shape-only lines of (J) on the actual residual. The
parent-dependent diagonal legal-guest stock is deliberately separate. -/
theorem protected_actual_pair_stock (p ε : Rat) (p0 : 0<p) (p1 : p≤1)
    (v4 : 4≤v) (small : ε≤p^3/8)
    {keep : NativePort v g→Bool} (H : ProtectedExtra p ε keep)
    (G : Graph v) (allow : Fin g×Fin v→Bool) (S : ProtectedSurvival keep G allow)
    (D B : Nat) (edgeCap : ∀ x,(oldNeighbors S.old x).length≤D) (slotCap : ∀ i,(S.masked i).length≤B)
    (d : (2:Rat)*(D:Rat)≤p^3/8*(v:Rat)) (b : (D:Rat)+2*(B:Rat)≤p^3/8*(v:Rat)) :
    (∀ y x,y≠x→p^3/4*(v:Rat)≤((retainedNeighbors G y x).length:Rat)) ∧
      (∀ y i j,p^3/4*(v:Rat)≤((commonTags G allow y i j).length:Rat)) := by
  obtain ⟨w,_,same,seen⟩ := H
  have v0 : 0≤(v:Rat) := Rat.natCast_nonneg
  have p2 := Rat.pow_nonneg (n:=2) (Rat.le_of_lt p0)
  have p3 := Rat.pow_nonneg (n:=3) (Rat.le_of_lt p0)
  have q : p^3≤p^2 := by
    have q := Rat.mul_le_mul_of_nonneg_left p1 p2
    rwa [←Rat.pow_succ,Rat.mul_one] at q
  have l2 := Rat.natCast_le_natCast.mpr (show v≤2*(v-2) by omega)
  have l1 := Rat.natCast_le_natCast.mpr (show v≤2*(v-1) by omega)
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at l1 l2
  have a2 := Rat.mul_le_mul_of_nonneg_right l2 p3
  have a1 := Rat.mul_le_mul_of_nonneg_right l1 p3
  have lo := Rat.mul_le_mul_of_nonneg_right small v0
  constructor
  · intro y x ne
    have r := S.paid_path_bound same y x
    have m := protected_complete_path_mean (g:=g) p (Rat.le_of_lt p0) y x ne
    have h := (seen (.paths y x)).1
    simp only [RawStockLabel.terms,ite_eq_right ne] at h
    have z := Rat.mul_le_mul_of_nonneg_left q (Rat.natCast_nonneg (a:=v-2))
    have u := Rat.natCast_le_natCast.mpr (edgeCap y)
    have t := Rat.natCast_le_natCast.mpr (edgeCap x)
    simp only [Rat.div_def] at lo d ⊢
    grind
  · intro y i j
    have r := S.paid_mask_bound same y i j
    have m := protected_complete_mask_mean p (Rat.le_of_lt p0) p1 y i j
    have h := (seen (.masks y i j)).1
    simp only [RawStockLabel.terms] at h
    have u := Rat.natCast_le_natCast.mpr (edgeCap y)
    have c := Rat.natCast_le_natCast.mpr (slotCap i)
    have t := Rat.natCast_le_natCast.mpr (slotCap j)
    simp only [Rat.div_def] at lo b ⊢
    grind

end BHPT.TerminalMoments
