module
public import BHPT.PathCaseEndpointSides

@[expose] public section

/-! The same actual uniform permutation controls the Stage C paired
index, one-body, and two-anchor side tests. -/
namespace BHPT.PathCase.Relabel
open AtomPrep.PinSample Coins Nibble BHPT.SmallCore StageG.ConditionalBanks StageG
variable {α : Type} [DecidableEq α]

private theorem broaden_width {A : List α} {n : Nat} {F : List α→Rat} {c d : Rat}
    (h : c≤d) (w : Width A n F c) : Width A n F d := by
  intro W len wn sub u hu v hv
  have e := w W len wn sub u hu v hv
  exact ⟨by have k:=e.1; grind only,by have k:=e.2; grind only⟩

theorem onSide_layout {b : Nat} (o : Fin (hostOrder b)) (W : List (Fin (hostOrder b)))
    (len : W.length=2*b) (nd : W.Nodup) (out : o∉W) (cover : ∀ x,x≠o→x∈W)
    (s : Bool) (x : Fin (hostOrder b)) :
    onSide b W s x = activeBank (layoutOfDraw o W len nd out cover) s x := by
  unfold activeBank onSide
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,decide_eq_true_eq,List.mem_map, List.mem_finRange,true_and]
  apply exists_congr
  intro i
  have hi := i.isLt
  have ok : sideSlot s i.val<W.length := by cases s <;> simp [sideSlot] <;> omega
  rw [List.getElem?_eq_getElem ok,Option.some.injEq]
  cases s <;> rfl

theorem indexed_layout {b : Nat} (o : Fin (hostOrder b)) (W : List (Fin (hostOrder b)))
    (len : W.length=2*b) (nd : W.Nodup) (out : o∉W) (cover : ∀ x,x≠o→x∈W)
    (Q : Fin (hostOrder b)→Fin (hostOrder b)→Bool) :
    permIndexScore b Q W =
      (((List.finRange b).countP fun i =>
        Q ((layoutOfDraw o W len nd out cover).left.toFun i)
          ((layoutOfDraw o W len nd out cover).right.toFun i)):Rat) := by
  unfold permIndexScore
  rw [←sum_events]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have hi := i.isLt
  let L := layoutOfDraw o W len nd out cover
  have e₁ : W[2*i.val]? = some (L.left.toFun i) := List.getElem?_eq_getElem (by omega)
  have e₂ : W[2*i.val+1]? = some (L.right.toFun i) := List.getElem?_eq_getElem (by omega)
  simp [pairAt,e₁,e₂,L]

private theorem full_permutation {A W : List α} (nd : A.Nodup)
    (wn : W.Nodup) (len : W.length=A.length) (sub : W⊆A) : W.Perm A := by
  apply (List.perm_ext_iff_of_nodup wn nd).mpr
  intro a
  refine ⟨fun h => sub h,fun ha => ?_⟩
  apply Classical.byContradiction
  intro na
  have e : W⊆A.erase a := fun v hv =>
    (List.mem_erase_of_ne (fun (e : v=a) => na (e ▸ hv))).mpr (sub hv)
  have l := wn.length_le_of_subset e
  rw [List.length_erase_of_mem ha] at l
  have k := List.length_pos_of_mem ha
  omega

/-- One master uniform draw pays the ordered pair tests AND original
anchor-side catalogue. The pair list is a list of occurrences, not a
set, and its multiplicity is charged in the common width. Tests may
restrict that list by any frozen availability or adjacency predicate.
The called dyadic jump/variance checks are explicit so a growing
multiplicity bound does not get treated as a fixed constant. -/
theorem choose_uniform_stageC {ι κ : Type}
    (A : List α) (b K M : Nat) (nd : A.Nodup) (len : A.length=2*b) (bn : 1≤b)
    (T : List ι) (U : List κ) (many : T.length+U.length≤(2*b)^K)
    (p q : ι→α→Bool) (E : κ→List (α×α)) (s t : κ→Bool)
    (active : ∀ i∈U,∀ e∈E i,e.1∈A ∧ e.2∈A ∧ e.1≠e.2)
    (cap : ∀ i∈U,∀ x∈A,(E i).countP (contains x)≤M)
    (z : Rat) (z0 : 0<z)
    (jump : (dyadicScale (2*b) K z z0).scale*((2*max 1 M:Nat):Rat)≤1/2)
    (variance :
      let D := (dyadicScale (2*b) K z z0).scale*((2*max 1 M:Nat):Rat);
      2*D*D*((2*b:Nat):Rat)≤1/2) :
    ∃ W : List α,W.Perm A ∧
      (∀ i∈T,
        let μ := (b:Rat) * ((A.countP (p i):Rat)*(A.countP (q i):Rat) -
          (A.countP (fun x => p i x && q i x):Rat)) *
            ((A.length:Rat)⁻¹ * (((A.length-1:Nat):Rat)⁻¹));
        let X := permIndexScore b (fun x y => p i x && q i y) W;
        -z<X-μ ∧ X-μ<z) ∧
      (∀ i∈U,
        let μ := ((E i).length:Rat)*((sideWays b (s i) (t i):Rat) *
          ((A.length:Rat)⁻¹ * (((A.length-1:Nat):Rat)⁻¹)));
        let X := endpointScore b (E i) (s i) (t i) W;
        -z<X-μ ∧ X-μ<z) := by
  let F := Sum.elim (fun i => permIndexScore b (fun x y => p i x && q i y))
      (fun i => endpointScore b (E i) (s i) (t i))
  let S := T.map Sum.inl ++ U.map Sum.inr
  let w := ((2*max 1 M:Nat):Rat)
  have sz : S.length≤(2*b)^K := by simpa only [S,List.length_append,List.length_map] using many
  have fw : ∀ i∈S,Width A (2*b) (F i) w := by
    intro i hi
    cases i with
    | inl i =>
      have le : 2≤w := by
        have k : 2≤2*max 1 M := by have h:=Nat.le_max_left 1 M;omega
        simpa only [w,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr k
      exact broaden_width le (perm_index_width A b _)
    | inr i =>
      have iu : i∈U := by simpa [S] using hi
      have le : ((2*M:Nat):Rat)≤w := Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_left _ (Nat.le_max_right ..))
      exact broaden_width le (endpoint_width A b M (E i) (s i) (t i) (cap i iu))
  obtain ⟨W,wl,wn,sub,h⟩ := choose_uniform_at_scale A (2*b) (2*b) K nd (by omega)
    (by omega) z z0 S sz F w Rat.natCast_nonneg jump variance fw
  refine ⟨W,full_permutation nd wn (by omega) sub,?_,?_⟩
  · intro i hi
    have e := h (Sum.inl i) (by simp [S,hi])
    dsimp only [F,Sum.elim] at e
    rw [show takeMean A (2*b) (permIndexScore b (fun x y => p i x && q i y)) =
      (b:Rat) * ((A.countP (p i):Rat)*(A.countP (q i):Rat) -
          (A.countP (fun x => p i x && q i x):Rat)) *
            ((A.length:Rat)⁻¹ * (((A.length-1:Nat):Rat)⁻¹))
      from paired_product_center A b nd len (p i) (q i)] at e
    exact e
  · intro i hi
    have e := h (Sum.inr i) (by simp [S,hi])
    dsimp only [F,Sum.elim] at e
    rw [endpoint_score_mean A b nd len (s i) (t i) (E i) (active i hi)] at e
    exact e


/-- Realized endpoint indicators use the same physical layout as the
ordered pool counts, including an actual mate pair from one index. -/
theorem endpoint_layout {b : Nat} (o : Fin (hostOrder b)) (W : List (Fin (hostOrder b)))
    (len : W.length=2*b) (nd : W.Nodup) (out : o∉W) (cover : ∀ x,x≠o→x∈W)
    (s t : Bool) (E : List (Fin (hostOrder b)×Fin (hostOrder b))) :
    endpointScore b E s t W = (E.countP (fun e =>
      activeBank (layoutOfDraw o W len nd out cover) s e.1 &&
      activeBank (layoutOfDraw o W len nd out cover) t e.2):Rat) := by
  unfold endpointScore
  apply congrArg (fun a : Nat => (a:Rat))
  apply congrArg E.countP
  funext e
  rw [endpointBit,onSide_layout o W len nd out cover,onSide_layout o W len nd out cover]

private theorem named_bank_iff {b : Nat} (L : SideLayout b) (s t : Bool) (i : Fin b) :
    activeBank L s (FStock.named L t i)=true ↔ s=t := by
  simp only [activeBank,decide_eq_true_eq,List.mem_map,List.mem_finRange,true_and]
  cases s <;> cases t <;> simp [FStock.named,FStock.embed]
  · intro j h
    exact L.separate j i h
  · intro j h
    exact L.separate i j h.symm

/-- Mates are not two independent label-bank variables on a fixed
matching. Two prescribed equal sides fail for this actual pair; the
two opposite prescriptions are distinguished by its orientation. -/
theorem realized_mates {b : Nat} (o : Fin (hostOrder b)) (W : List (Fin (hostOrder b)))
    (len : W.length=2*b) (nd : W.Nodup) (out : o∉W) (cover : ∀ x,x≠o→x∈W)
    (s t : Bool) (i : Fin b) :
    let L := layoutOfDraw o W len nd out cover;
    endpointBit b W s t (L.left.toFun i,L.right.toFun i)=true ↔ s=false ∧ t=true := by
  dsimp only [endpointBit]
  rw [onSide_layout o W len nd out cover,onSide_layout o W len nd out cover,Bool.and_eq_true_iff]
  exact and_congr (named_bank_iff _ _ false i) (named_bank_iff _ _ true i)

/-- A one-body frozen read uses the same product index slot observer,
with the other side unrestricted. Exact overlap subtraction gives
half the original physical palette count rather than an iid shortcut. -/
theorem one_body_slot_mean (A : List α) (b : Nat) (nd : A.Nodup)
    (len : A.length=2*b) (b0 : 0<b) (Q : α→Bool) (s : Bool) :
    takeMean A (2*b) (permIndexScore b (fun x y => if s then Q y else Q x)) =
      (A.countP Q:Rat)/2 := by
  have c : (A.length:Rat)=2*(b:Rat) := by rw [len,Rat.natCast_mul,Rat.natCast_ofNat]
  have c0 : 0<(A.length:Rat) := Rat.natCast_pos.mpr (by omega)
  have c1 : 0<((A.length-1:Nat):Rat) := Rat.natCast_pos.mpr (by omega)
  have cast : ((A.length-1:Nat):Rat)=(A.length:Rat)-1 := by
    have t : A.length-1+1=A.length := by omega
    have g := congrArg (fun n:Nat => (n:Rat)) t
    rw [Rat.natCast_add,Rat.natCast_ofNat] at g
    grind only
  have h (m : Rat) :
      (b:Rat)*(m*(A.length:Rat)-m)*((A.length:Rat)⁻¹*(((A.length-1:Nat):Rat)⁻¹))=m/2 := by
    rw [show m*(A.length:Rat)-m=m*((A.length-1:Nat):Rat) by rw [cast]; grind only]
    rw [show (b:Rat)*(m*((A.length-1:Nat):Rat))*
        ((A.length:Rat)⁻¹*(((A.length-1:Nat):Rat)⁻¹)) =
      (((A.length-1:Nat):Rat)*(((A.length-1:Nat):Rat)⁻¹))*
        ((b:Rat)*(A.length:Rat)⁻¹)*m by grind only]
    rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt c1),Rat.one_mul,c]
    have cancel : (b:Rat)*(2*(b:Rat))⁻¹=(2:Rat)⁻¹ := by
      rw [Rat.inv_mul_rev,←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr b0)),
        Rat.one_mul]
    rw [cancel,Rat.div_def,Rat.mul_comm]
  cases s
  · rw [show (fun x y => if false then Q y else Q x)=(fun x _ => Q x && true) from
      funext fun _ => funext fun _ => (Bool.and_true _).symm]
    unfold permIndexScore
    rw [paired_product_center A b nd len Q (fun _ => true)]
    simpa using h (A.countP Q:Rat)
  · rw [show (fun x y => if true then Q y else Q x)=(fun _ y => true && Q y) from
      funext fun _ => funext fun _ => (Bool.true_and _).symm]
    unfold permIndexScore
    rw [paired_product_center A b nd len (fun _ => true) Q]
    rw [Rat.mul_comm (A.countP (fun _:α => true):Rat) (A.countP Q:Rat)]
    simpa using h (A.countP Q:Rat)


/-- At a fixed original host, restrict E to its actual outgoing anchor
occurrences (repetitions and guest filters intact). Testing both possible
sides of that fixed host in the master catalogue controls the opposite
endpoint count, without a second sample or a fresh independence claim. -/
theorem opposite_count_rejoin {b : Nat} (o : Fin (hostOrder b)) (W : List (Fin (hostOrder b)))
    (len : W.length=2*b) (nd : W.Nodup) (out : o∉W) (cover : ∀ x,x≠o→x∈W)
    (t : Bool) (E : List (Fin (hostOrder b)×Fin (hostOrder b))) (live : ∀ e∈E,e.1≠o) :
    endpointScore b E false t W+endpointScore b E true t W =
      (E.countP (fun e => onSide b W t e.2):Rat) := by
  let L := layoutOfDraw o W len nd out cover
  have e (a : Fin (hostOrder b)×Fin (hostOrder b)) (ha : a∈E) :
      indicator (endpointBit b W false t a)+indicator (endpointBit b W true t a) =
        indicator (onSide b W t a.2) := by
    have split := L.exhaustive a.1
    rcases split with h|⟨i,hi⟩|⟨i,hi⟩
    · exact False.elim (live a ha h)
    · have hs : onSide b W false a.1=true := by
        rw [onSide_layout o W len nd out cover,←hi]
        exact (named_bank_iff L false false i).mpr rfl
      have ht : onSide b W true a.1=false := by
        rw [onSide_layout o W len nd out cover,←hi,Bool.eq_false_iff]
        exact fun h => Bool.noConfusion ((named_bank_iff L true false i).mp h)
      simp [endpointBit,hs,ht,indicator,Rat.add_zero]
    · have hs : onSide b W true a.1=true := by
        rw [onSide_layout o W len nd out cover,←hi]
        exact (named_bank_iff L true true i).mpr rfl
      have ht : onSide b W false a.1=false := by
        rw [onSide_layout o W len nd out cover,←hi,Bool.eq_false_iff]
        exact fun h => Bool.noConfusion ((named_bank_iff L false true i).mp h)
      simp [endpointBit,hs,ht,indicator,Rat.zero_add]
  unfold endpointScore
  rw [←sum_events E (endpointBit b W false t),←sum_events E (endpointBit b W true t),
    ←rat_sum_map_add,List.map_congr_left e,sum_events]

end BHPT.PathCase.Relabel
