module
public import BHPT.PathCStaticTransfer

@[expose] public section

/-! Restrict the perturbation estimate to the real J₀ owners and the
actual active palette. Full guest/host occurrence prices give the
restricted costs with no extra normalization or independence. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
  ConditionalBanks CPrecharge
variable {b m j q g n t : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S : Sweep I}
local notation "V" => Fin (hostOrder b)

private theorem edits_map_le {α β : Type} (A : List α) (Y : List β) (f : α→β)
    (nd : (A.map f).Nodup) (sub : A.map f ⊆ Y) (p q : β→Bool) :
    edits A (p ∘ f) (q ∘ f) ≤ edits Y p q := by
  unfold edits
  change A.countP ((fun x=>p x != q x) ∘ f) ≤ _
  rw [←List.countP_map,List.countP_eq_length_filter,List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset (nd.filter _)
  intro x hx
  obtain ⟨a,e⟩ := List.mem_filter.mp hx
  exact List.mem_filter.mpr ⟨sub a,e⟩

variable (U : LaunchDeck L S j q g n t)

theorem actual_d_row_edit (i : Fin j) {r : Nat} (cap : SweepCaps S L r) :
    edits (oddPalette L.special) (U.raw (U.dOwner i)) (U.short.before i)≤11+6*r := by
  have sub : (oddPalette L.special).Sublist (List.finRange (hostOrder b)) :=
    List.erase_sublist
  have k := S.row_edits (L:=L) U.raw U.rawClosed (U.dOwner i)
  have w := cap.interior (U.dOwner i)
  exact Nat.le_trans (sub.countP_le (p:=_)) (Nat.le_trans k (by omega))

theorem actual_d_col_edit {r : Nat} (cap : SweepCaps S L r) (x : V) (away : x≠L.special) :
    edits (List.finRange j) (fun i=>U.raw (U.dOwner i) x) (fun i=>U.short.before i x)≤2*r := by
  have nd : ((List.finRange j).map U.dOwner).Nodup :=
    List.Pairwise.map _ (fun _ _ ne e => ne (U.dOwnerInj e)) (List.nodup_finRange _)
  have h := edits_map_le (List.finRange j) (List.finRange m) U.dOwner nd
    (fun _ _ => List.mem_finRange _) (fun i=>U.raw i x) (fun i=>S.afterFree L U.raw i x)
  exact Nat.le_trans h (Nat.le_trans (S.column_edits U.raw x away) (cap.host x away))

private theorem real_addresses_nodup : (realAddresses C).Nodup := by
  unfold realAddresses List.Nodup
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    exact List.pairwise_map.mpr ((List.nodup_finRange _).imp
      (fun ne eq => ne (eq_of_heq (Sigma.mk.inj (α:=Fin m) (β:=fun z => Fin (C z).count) eq).2)))
  · exact (List.nodup_finRange m).imp (fun ne a ha c hc eq => by
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hc
      exact ne (congrArg Sigma.fst eq))

theorem actual_d_pins_active (i : Fin j) (x : V) (hx : x∈U.short.oldAnchors i) :
    x≠L.special := by
  obtain ⟨a,k,rfl⟩ := (U.short.oldMask_iff i x).mp hx
  let addr : CropAddress C := ⟨U.dOwner i,U.dAddr i a⟩
  have placed : addr ∈ ((DPair.addresses j q).map (fun z =>
      (⟨U.dOwner z.1,U.dAddr z.1 z.2⟩ : CropAddress C))) :=
    List.mem_map.mpr ⟨(i,a),DPair.mem_addresses _,rfl⟩
  have dis := (List.nodup_append.mp (U.cover.nodup_iff.mpr real_addresses_nodup)).2.2
  have unspent : addr∉S.before := fun h => dis addr h addr (List.mem_append_left _ (List.mem_append_left _ placed)) rfl
  cases k
  · exact fun h => unspent (U.specialPaid addr (.inl h))
  · exact fun h => unspent (U.specialPaid addr (.inr h))

theorem actual_d_pins_nodup (i : Fin j) : (U.short.oldAnchors i).Nodup := by
  change ((List.finRange q).flatMap (fun a=>[U.short.old i a false,U.short.old i a true])).Nodup
  apply List.pairwise_flatMap.mpr
  have inj {x y : Fin q × Bool} (same : U.short.old i x.1 x.2=U.short.old i y.1 y.2) : x=y :=
    U.short.old_injective i same
  have sides (a : Fin q) : U.short.old i a false≠U.short.old i a true :=
    fun e=>Bool.noConfusion (congrArg Prod.snd (inj (x:=(a,false)) (y:=(a,true)) e))
  refine ⟨fun a _=>by simpa using sides a,(List.nodup_finRange q).imp ?_⟩
  intro a d ne x hx y hy same
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact ne (congrArg Prod.fst (inj (x:=(a,false)) (y:=(d,false)) same))
  · exact ne (congrArg Prod.fst (inj (x:=(a,false)) (y:=(d,true)) same))
  · exact ne (congrArg Prod.fst (inj (x:=(a,true)) (y:=(d,false)) same))
  · exact ne (congrArg Prod.fst (inj (x:=(a,true)) (y:=(d,true)) same))

theorem RawDTests.pay_actual {allPins : Fin j→List V} {F d ξ g' e : Rat} {r point losses : Nat}
    (rawTest : RawDTests (oddPalette L.special) L.special I.residual
      (fun i=>U.raw (U.dOwner i)) allPins q F d ξ g')
    (caps : SweepCaps S L r)
    (pinCap : ∀ x≠L.special,edits (List.finRange j) (fun i=>decide (x∈allPins i))
      (fun i=>decide (x∈U.short.oldAnchors i))≤point)
    (pinRows : ∀ i,∃ lost : List V,lost.length≤losses ∧
      (allPins i).Perm (U.short.oldAnchors i++lost))
    (graphFee : ξ≤e) (rowFee : ((11+6*r:Nat):Rat)+ξ≤e)
    (guestFee : ((8*(2*r):Nat):Rat)+ξ≤e) (nearFee : (losses:Rat)+ξ≤e)
    (pinFee : ((point+2*(2*r):Nat):Rat)+ξ≤e) :
    Static (oddPalette L.special) L.special I.residual U.short.before U.short.oldAnchors q F d e g' :=
  rawTest.pay (fun i x hx=>(S.afterFree_true U.raw (U.dOwner i) x).mp hx |>.1)
    (fun i=>actual_d_row_edit U i caps) (actual_d_col_edit U caps) pinCap pinRows
    (actual_d_pins_active U) (actual_d_pins_nodup U)
    graphFee rowFee guestFee nearFee pinFee

end BHPT.PathCase.StageG.CPanel
