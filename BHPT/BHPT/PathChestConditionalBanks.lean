module
public import BHPT.PathChestRawPoolLower
public import BHPT.PathChestCoinTests

@[expose] public section

/-! Fix the graph, guest masks and unordered pairs after B. Given
those pairs, the uniforms deciding which endpoint is in which
bank are fresh, independent fair bits. The projection counts
use arbitrary distinct physical roots, not paired-index words. -/
namespace BHPT.PathCase.StageG.ConditionalBanks
open BHPT.Coins BHPT.Nibble BHPT.SmallCore BHPT.TerminalMoments Engine

variable {b : Nat} (L : SideLayout b)

def bankSite (ω : Fin b→Bool) (side : Bool) (i : Fin b) :=
  FStock.named L (side != ω i) i

def count (Q : Fin (hostOrder b)→Bool) (side : Bool) (ω : Fin b→Bool) :=
  (List.finRange b).countP fun i => Q (bankSite L ω side i)

def mkTerm (p q : Bool) (i : Fin b) : TestTerm (Fin b) :=
  match p,q with
  | false,false => ⟨[],0,Rat.le_refl⟩
  | true,true => ⟨[],(b:Rat)⁻¹,RawColumn.unitWeight_nonneg _⟩
  | true,false => ⟨[(i,false)],(b:Rat)⁻¹,RawColumn.unitWeight_nonneg _⟩
  | false,true => ⟨[(i,true)],(b:Rat)⁻¹,RawColumn.unitWeight_nonneg _⟩

def bankTerm (Q : Fin (hostOrder b)→Bool) (side : Bool) (i : Fin b) : TestTerm (Fin b) :=
  mkTerm (Q (FStock.named L side i)) (Q (FStock.named L (!side) i)) i

def terms (Q : Fin (hostOrder b)→Bool) (side : Bool) :=
  (List.finRange b).map (bankTerm L Q side)

theorem term_rank (Q : Fin (hostOrder b)→Bool) (side : Bool) (i : Fin b) :
    (bankTerm L Q side i).weight≤(1:Rat)/(b:Rat) ∧ (bankTerm L Q side i).bits.length≤1 := by
  unfold bankTerm
  cases Q (FStock.named L side i) <;> cases Q (FStock.named L (!side) i) <;>
    simp [mkTerm,Rat.div_def] <;> exact RawColumn.unitWeight_nonneg _

theorem term_read (Q : Fin (hostOrder b)→Bool) (side : Bool) (i : Fin b) (a : Fin b) :
    (bankTerm L Q side i).inspects a=true → a=i := by
  unfold bankTerm
  cases Q (FStock.named L side i) <;> cases Q (FStock.named L (!side) i) <;>
    simp [mkTerm,TestTerm.inspects]

theorem term_score (Q : Fin (hostOrder b)→Bool) (side : Bool) (i : Fin b) (ω : Fin b→Bool) :
    (bankTerm L Q side i).score ω = (b:Rat)⁻¹*indicator (Q (bankSite L ω side i)) := by
  have f : Q (bankSite L ω side i) = if ω i then Q (FStock.named L (!side) i)
      else Q (FStock.named L side i) := by
    cases side <;> cases r : ω i <;> simp [bankSite,r]
  rw [f]
  unfold bankTerm TestTerm.score
  cases p : Q (FStock.named L side i) <;> cases q : Q (FStock.named L (!side) i) <;>
    cases r : ω i <;> simp [mkTerm,r,takes,validBit,indicator]

private theorem indicator_sum (L' : List α) (p : α→Bool) :
    (L'.map (fun x => indicator (p x))).sum = (L'.countP p:Rat) := by
  induction L' with
  | nil => rfl
  | cons a L' ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    cases h : p a <;> simp [indicator,h,Rat.natCast_add,Rat.add_comm,Rat.add_zero]

theorem score_count (Q : Fin (hostOrder b)→Bool) (side : Bool) (ω : Fin b→Bool) :
    score (terms L Q side) ω = (count L Q side ω:Rat)*(b:Rat)⁻¹ := by
  unfold score terms count
  rw [List.map_map]
  simp only [Function.comp_def,term_score]
  rw [rat_sum_map_scale]
  rw [indicator_sum,Rat.mul_comm]

theorem term_mean (Q : Fin (hostOrder b)→Bool) (side : Bool) (i : Fin b) :
    expectation fairBit (List.finRange b) ((bankTerm L Q side i).score) =
      (b:Rat)⁻¹*((indicator (Q (FStock.named L side i))+
        indicator (Q (FStock.named L (!side) i)))/2) := by
  let T := bankTerm L Q side i
  have nd : (T.bits.map Prod.fst).Nodup := by
    unfold T bankTerm
    cases Q (FStock.named L side i) <;> cases Q (FStock.named L (!side) i) <;> simp [mkTerm]
  have sub : T.bits.map Prod.fst⊆List.finRange b := fun x _ => List.mem_finRange x
  change expectation fairBit (List.finRange b) (fun ω => T.weight*indicator (takes T.bits ω))=_
  rw [exp_scale,joint_event fairBit (List.finRange b) T.bits (List.nodup_finRange _) nd sub]
  unfold T bankTerm
  cases p : Q (FStock.named L side i) <;> cases q : Q (FStock.named L (!side) i) <;>
    simp [mkTerm,indicator,prescribedWeight,fairBit,Rat.div_def] <;> grind

def unbanked (Q : Fin (hostOrder b)→Bool) :=
  (List.finRange b).countP (fun i => Q (L.left.toFun i)) +
    (List.finRange b).countP (fun i => Q (L.right.toFun i))

theorem mean (Q : Fin (hostOrder b)→Bool) (side : Bool) :
    expectation fairBit (List.finRange b) (score (terms L Q side)) =
      (unbanked L Q:Rat)*(b:Rat)⁻¹/2 := by
  let W := List.finRange b
  have d : score (terms L Q side) = fun ω => (W.map fun i => (bankTerm L Q side i).score ω).sum := by
    funext ω
    simp only [score,terms,W,List.map_map,Function.comp_def]
  rw [d,expectation_sum,List.map_congr_left (fun i _ => term_mean L Q side i)]
  rw [rat_sum_map_scale]
  simp only [Rat.div_def]
  have e : (fun i : Fin b => (indicator (Q (FStock.named L side i)) +
      indicator (Q (FStock.named L (!side) i)))*(2:Rat)⁻¹) =
        fun i => (2:Rat)⁻¹*(indicator (Q (FStock.named L side i)) +
          indicator (Q (FStock.named L (!side) i))) := funext (fun _ => Rat.mul_comm _ _)
  rw [e,rat_sum_map_scale,rat_sum_map_add,indicator_sum,indicator_sum]
  have eq (a : Rat) : (b:Rat)⁻¹ * ((2:Rat)⁻¹ * a) = a * (b:Rat)⁻¹ * (2:Rat)⁻¹ := by
    rw [Rat.mul_comm (2:Rat)⁻¹ a, ←Rat.mul_assoc, Rat.mul_comm (b:Rat)⁻¹ a]
  cases side <;> simp [W,FStock.named,FStock.embed,unbanked,Rat.natCast_add,Rat.add_comm,eq]

/-- Conditional on the unordered pairs, simultaneous concentration
for polynomially many frozen, one-body label sets. Full permutation
pair-product tests are not being replaced by one-body tests. -/
theorem choose {ι : Type} (T : List ι) (Q : ι→Fin (hostOrder b)→Bool) (side : ι→Bool)
    (K : Nat) (z : Rat) (z0 : 0<z) (big : rawCutoff K z 2≤b) (many : T.length≤b^K) :
    ∃ ω∈outcomes (List.finRange b),∀ i∈T,
      -z < (count L (Q i) (side i) ω:Rat)*(b:Rat)⁻¹-(unbanked L (Q i):Rat)*(b:Rat)⁻¹/2 ∧
      (count L (Q i) (side i) ω:Rat)*(b:Rat)⁻¹-(unbanked L (Q i):Rat)*(b:Rat)⁻¹/2 < z := by
  have sz : rawCutoff K z (1+(1:Rat)*1)≤b := by
    have h : (1:Rat)+1*1=2 := by grind
    simpa only [h] using big
  obtain ⟨ω,hw,good⟩ := chooseRawUnits K 1 1 z z0 b sz (List.finRange b) fairBit T
    (fun i => terms L (Q i) (side i)) (List.nodup_finRange _) (fun a _ => fair_ok a) many
    (fun i _ => by simp [terms,Nat.one_mul])
    (fun i _ t ht => by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
      exact term_rank L (Q i) (side i) a)
    (fun i _ a _ => by
      rw [terms,List.filter_map,List.length_map]
      apply singleton_count_by_unique _ (List.nodup_finRange _)
      intro x y _ _ h1 h2
      exact (term_read L (Q i) (side i) x a h1).symm.trans (term_read L (Q i) (side i) y a h2))
  exact ⟨ω,hw,fun i hi => by simpa only [score_count,mean] using good i hi⟩

/-- Concrete J2 pool statistic. The caller freezes the true B/C graph,
the guest mask and the original physical roots before exposing these
orientation bits. -/
noncomputable def poolLabel (H : Graph (hostOrder b)) (free : Fin (hostOrder b)→Bool)
    (Y : List (Fin (hostOrder b))) (x : Fin (hostOrder b)) :=
  free x && Y.all (fun y => AdjBit H x y)

theorem pool_half_window {ι : Type} (T : List ι) (H : Graph (hostOrder b))
    (free : ι→Fin (hostOrder b)→Bool) (Y : ι→List (Fin (hostOrder b))) (side : ι→Bool)
    (K : Nat) (z : Rat) (z0 : 0<z) (big : rawCutoff K z 2≤b) (many : T.length≤b^K) :
    ∃ ω∈outcomes (List.finRange b),∀ i∈T,
      Near (count L (poolLabel H (free i) (Y i)) (side i) ω:Rat)
        ((unbanked L (poolLabel H (free i) (Y i)):Rat)/2) ((b:Rat)*z) := by
  obtain ⟨ω,mem,good⟩ := choose L T (fun i => poolLabel H (free i) (Y i)) side K z z0 big many
  have b0 : 0 < (b:Rat) := by
    have h := (rawSizeReady K z 2 b big).1
    have _ := Nat.log2_le_self b
    exact Rat.natCast_pos.mpr (by omega)
  refine ⟨ω,mem,?_⟩
  intro i hi
  obtain ⟨lo,up⟩ := good i hi
  have lo' := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt lo) (Rat.le_of_lt b0)
  have up' := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt up) (Rat.le_of_lt b0)
  have e (a d : Rat) : (a*(b:Rat)⁻¹-d*(b:Rat)⁻¹/2)*(b:Rat)=a-d/2 := by
    rw [show a*(b:Rat)⁻¹-d*(b:Rat)⁻¹/2=(a-d/2)*(b:Rat)⁻¹ by
      simp only [Rat.div_def,Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul]
      grind only]
    rw [Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt b0),Rat.mul_one]
  rw [e,Rat.neg_mul] at lo'
  rw [e] at up'
  exact ⟨by grind only,by grind only⟩

theorem bank_inj (ω : Fin b→Bool) (s : Bool) {a i : Fin b} :
    bankSite L ω s a=bankSite L ω s i → a=i := position_eq

theorem opposite_apart (ω : Fin b→Bool) (a i : Fin b) :
    bankSite L ω false a≠bankSite L ω true i := by
  intro h
  have e := position_eq h
  subst i
  cases w : ω a <;> simp [bankSite,w,FStock.named,FStock.embed] at h
  · exact L.separate a a h
  · exact L.separate a a h.symm

theorem bank_active (ω : Fin b→Bool) (s : Bool) (i : Fin b) :
    bankSite L ω s i≠L.special := by
  cases s <;> cases w : ω i <;>
    simp [bankSite,w,FStock.named,FStock.embed,L.left_active,L.right_active]

def relabel (ω : Fin b→Bool) : SideLayout b where
  left := ⟨bankSite L ω false,bank_inj L ω false⟩
  right := ⟨bankSite L ω true,bank_inj L ω true⟩
  special := L.special
  separate := opposite_apart L ω
  left_active := bank_active L ω false
  right_active := bank_active L ω true
  exhaustive x := by
    rcases L.exhaustive x with e|⟨a,ha⟩|⟨a,ha⟩
    · exact .inl e
    · cases w : ω a
      · exact .inr (.inl ⟨a,by simpa [bankSite,w,FStock.named,FStock.embed] using ha⟩)
      · exact .inr (.inr ⟨a,by simpa [bankSite,w,FStock.named,FStock.embed] using ha⟩)
    · cases w : ω a
      · exact .inr (.inr ⟨a,by simpa [bankSite,w,FStock.named,FStock.embed] using ha⟩)
      · exact .inr (.inl ⟨a,by simpa [bankSite,w,FStock.named,FStock.embed] using ha⟩)

theorem count_eq_active (Q : Fin (hostOrder b)→Bool) (side : Bool) (ω : Fin b→Bool) :
    count L Q side ω =
      (List.finRange (hostOrder b)).countP (fun x => activeBank (relabel L ω) side x && Q x) := by
  let S := (List.finRange b).filter (fun i => Q (bankSite L ω side i))
  let T := (List.finRange (hostOrder b)).filter (fun x => activeBank (relabel L ω) side x && Q x)
  have sn : (S.map (bankSite L ω side)).Nodup :=
    List.pairwise_map.mpr (((List.nodup_finRange _).filter _).imp
      (fun ne eq => ne (bank_inj L ω side eq)))
  have h (i : Fin b) : FStock.named (relabel L ω) side i = bankSite L ω side i := by cases side <;> rfl
  have e : (S.map (bankSite L ω side)).Perm T := by
    apply (List.perm_ext_iff_of_nodup sn ((List.nodup_finRange _).filter _)).mpr
    intro x
    simp only [S,activeBank,List.mem_filter,List.mem_map,List.mem_finRange,true_and,
      Bool.and_eq_true_iff,decide_eq_true_eq,h]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,rfl⟩,hi⟩
    · rintro ⟨⟨i,rfl⟩,hi⟩
      exact ⟨i,hi,rfl⟩
  have w := e.length_eq
  rw [List.length_map] at w
  simpa only [S,T,count,List.countP_eq_length_filter] using w

theorem pool_eligible_count (H : Graph (hostOrder b)) (free : Fin (hostOrder b)→Bool)
    (Y : List (Fin (hostOrder b))) (side : Bool) (ω : Fin b→Bool) :
    count L (poolLabel H free Y) side ω =
      (PathMenu.eligible H (k:=0)
        (fun _ x => activeBank (relabel L ω) side x && free x) 0 Y).length := by
  rw [count_eq_active,List.countP_eq_length_filter]
  unfold PathMenu.eligible
  apply congrArg List.length
  apply List.filter_congr
  intro x _
  exact (Bool.and_assoc ..).symm

/-- The actual pre-D menu pays the one-body J2 pool lower forecast
certified on this balanced labelling, with one vacancy factor for
each original fixed root. -/
theorem pool_score_lower {m t d k : Nat} {Δ z : Rat}
    {S : Fin t → BHPT.AtomPrep.AtomTemplate (hostOrder b) m}
    (plan : MenuPlan S d k Δ)
    (H : Graph (hostOrder b)) (free : Fin (hostOrder b)→Bool)
    (Y : List (Fin (hostOrder b))) (side : Bool) (ω : Fin b→Bool)
    (h : Near (count L (poolLabel H free Y) side ω:Rat)
      ((unbanked L (poolLabel H free Y):Rat)/2) ((b:Rat)*z)) :
    ((unbanked L (poolLabel H free Y):Rat)/2-(b:Rat)*z)*plan.τ^Y.length ≤
      (Wire.menu S H (fun x => activeBank (relabel L ω) side x && free x) Y).score
        (remain plan.T plan.w) := by
  have hd := h.down
  have lo : (unbanked L (poolLabel H free Y):Rat)/2-(b:Rat)*z ≤
      (count L (poolLabel H free Y) side ω:Rat) := by grind only
  rw [pool_eligible_count] at lo
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right lo (Rat.le_of_lt (Rat.pow_pos plan.τ0)))
    (Wire.menu_score_lower S H _ Y _ (Rat.le_of_lt plan.τ0)
      (fun x _ y _ ne => plan.physical_survival (Edge.ofDistinct y x ne)))

end BHPT.PathCase.StageG.ConditionalBanks
