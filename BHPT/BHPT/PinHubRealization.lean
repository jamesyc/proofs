module
public import BHPT.PinSelectedRows
public import BHPT.AtomInnerColorProduct
public import BHPT.PinUniformStock

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor Binary
variable {l r v g : Nat}

structure HubOffer (l r : Nat) where
  line : Line l r→Bool
  demand : Nat
  positive : 0<demand

def HubOffer.unit (X : HubOffer l r) : Rat := (X.demand:Rat)⁻¹

theorem HubOffer.unit_nonneg (X : HubOffer l r) : 0≤X.unit :=
  Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr X.positive))

noncomputable def PinBank.hubOfferTest (B : PinBank l r) (n : Nat) (keep : Port l r→Bool)
    (X : HubOffer l r) : SelectedCopyTest (B.prepared n keep).colored.length :=
  B.hubRow n keep X.line X.unit X.unit_nonneg

/-- An actual common pin matching with both bounds for every hub
count. Only the outer forecast and the quantitative credit bounds
are inputs. In particular the true mean is not guessed from a
rounded or deterministic matching. -/
theorem choose_pin_hub_counts (K : Nat) (δ : Rat) (δ0 : 0<δ) :
    ∃ Q₀ : Nat,∀ Q≥Q₀,∀ {l r : Nat} (B : PinBank l r) (n d : Nat)
      (s lo : Rat) (_s0 : 0≤s) (_s1 : s≤1) (_l0 : 0≤lo) (_low : lo≤((1:Rat)/2)*(s-2*s^(d+1)))
      (keep : Port l r→Bool) (X : List (HubOffer l r)) (_count : X.length≤Q^K)
      (_room : ∀ x∈X, let T := B.hubOfferTest n keep x
        T.rowCredit (2^n) n d≤1/(Q:Rat) ∧
        T.rowCredit (2^n) n d*T.totalCredit (2^n) n d≤1/(Q:Rat)),
      ∃ ω∈outcomes (planAddresses (B.prepared n keep).colored.length n),∀ x∈X,
        x.unit*(((2^n:Nat):Rat)*lo^n*B.forecast n x.line keep)-δ≤
          x.unit*(B.selectedHubCount n d keep x.line ω:Rat) ∧
        x.unit*(B.selectedHubCount n d keep x.line ω:Rat)≤x.unit*B.forecast n x.line keep+δ := by
  obtain ⟨Q₀,choose⟩ := choose_selected_copy_tests K δ δ0
  refine ⟨Q₀,?_⟩
  intro Q hQ l r B n d s lo s0 s1 l0 low keep X count room
  let P := B.prepared n keep
  let F := B.hubOfferTest n keep
  obtain ⟨ω,has,all⟩ := choose Q hQ P.plan (2^n) d s s0 s1
    (protected_plan_degree P (B.live_nonneg keep) (B.live_cap keep))
    (X.map F) (by simpa only [List.length_map] using count) (fun T hT => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hT
      exact room x hx)
  refine ⟨ω,has,?_⟩
  intro x hx
  have E := all (F x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have score : scoreOf ((F x).family P.plan d)=
      fun w => x.unit*(B.selectedHubCount n d keep x.line w:Rat) :=
    funext (fun w => native_hub_count_score B n d keep x.line w x.unit x.unit_nonneg)
  rw [score,exp_scale] at E
  have h := B.hub_count_forecast n d x.line keep s lo s0 s1 l0 low
  have bot := Rat.mul_le_mul_of_nonneg_left h.1 x.unit_nonneg
  have top := Rat.mul_le_mul_of_nonneg_left h.2 x.unit_nonneg
  exact ⟨by have e := E.1; grind,by have e := E.2; grind⟩

theorem enough_for_actual_injection (X : HubOffer l r) (W : Nat) (F δ : Rat)
    (supply : 1+δ≤X.unit*F) (count : X.unit*F-δ≤X.unit*(W:Rat)) :
    X.demand≤W := by
  have h : 1≤X.unit*(W:Rat) := by grind
  have x0 : 0<(X.demand:Rat) := Rat.natCast_pos.mpr X.positive
  have q := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt x0)
  unfold HubOffer.unit at q
  rw [Rat.mul_one,←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt x0),Rat.one_mul] at q
  exact Rat.natCast_le_natCast.mp q

noncomputable def NativeBank.hubTips (B : NativeBank v g) (H : Fin g→Fin v→Prop)
    (names : B.named H) (n d : Nat) (keep : NativePort v g→Bool)
    (T : Line (Edge.complete v).length (slotTable g v).length→Bool)
    (ω : PlanAddress (B.prepared n keep).colored.length→Bool) : List (Fin v) :=
  ((markCopies (fun x => (B.prepared n keep).colored[x.val].1) T).filter
    (executePlan (B.prepared n keep).plan (readPlan ω) d).mask).map
    (fun x => (B.fiberName H names n keep x).tip)

theorem NativeBank.hub_tips_length (B : NativeBank v g) (H : Fin g→Fin v→Prop)
    (names : B.named H) (n d : Nat) (keep : NativePort v g→Bool)
    (T : Line (Edge.complete v).length (slotTable g v).length→Bool)
    (ω : PlanAddress (B.prepared n keep).colored.length→Bool) :
    (B.hubTips H names n d keep T ω).length=B.selectedHubCount n d keep T ω := by
  simp only [NativeBank.hubTips,PinBank.selectedHubCount,count,List.length_map]

/-- Chosen tips really are different vertices of this guest, not
merely different color-copy IDs. The matching's right port is
exactly the guest and its target host. -/
theorem NativeBank.hub_tips_distinct (B : NativeBank v g) (H : Fin g→Fin v→Prop)
    (names : B.named H) (n d : Nat) (keep : NativePort v g→Bool)
    (T : Line (Edge.complete v).length (slotTable g v).length→Bool)
    (ω : PlanAddress (B.prepared n keep).colored.length→Bool)
    (i : Fin g) (sameGuest : ∀ x, T (B.prepared n keep).colored[x.val].1=true→
      (B.fiberName H names n keep x).guest=i) : (B.hubTips H names n d keep T ω).Nodup := by
  let P := B.prepared n keep
  let A := executePlan P.plan (readPlan ω) d
  let L := markCopies (fun x : Fin P.colored.length => P.colored[x.val].1) T
  change ((L.filter A.mask).map (fun x => (B.fiberName H names n keep x).tip)).Nodup
  apply List.pairwise_map.mpr
  have nd : (L.filter A.mask).Nodup := ((List.nodup_finRange _).filter _).filter _
  apply nd.imp_of_mem
  intro x y hx hy ne eq
  have xG := sameGuest x (List.mem_filter.mp (List.mem_filter.mp hx).1).2
  have yG := sameGuest y (List.mem_filter.mp (List.mem_filter.mp hy).1).2
  have both : (P.colored[x.val].1).2=(P.colored[y.val].1).2 := by
    rw [B.fiber_name_line H names n keep x,B.fiber_name_line H names n keep y]
    apply Fin.ext
    simp only [pinLine,indexIn,xG,yG,eq]
  exact A.true_disjoint ⟨ne,.inr both⟩ (List.mem_filter.mp hx).2 (List.mem_filter.mp hy).2

theorem NativeBank.sample_real_hub_tips (B : NativeBank v g) (H : Fin g→Fin v→Prop)
    (names : B.named H) (n d : Nat) (keep : NativePort v g→Bool)
    (T : Line (Edge.complete v).length (slotTable g v).length→Bool)
    (ω : PlanAddress (B.prepared n keep).colored.length→Bool)
    (i : Fin g) (sameGuest : ∀ x, T (B.prepared n keep).colored[x.val].1=true→
      (B.fiberName H names n keep x).guest=i)
    (w j : Nat) (fit : w≤B.selectedHubCount n d keep T ω) (lt : j<w)
    (f : Fin v→Rat) :
    let L := B.hubTips H names n d keep T ω
    PinSample.takeMean L w (PinSample.valueAt j f)=
      (L.map f).sum*(B.selectedHubCount n d keep T ω:Rat)⁻¹ := by
  let L := B.hubTips H names n d keep T ω
  have E : L.length=B.selectedHubCount n d keep T ω := B.hub_tips_length H names n d keep T ω
  change PinSample.takeMean L w (PinSample.valueAt j f)=_
  rw [PinSample.uniform_slot_observable L w j
    (B.hub_tips_distinct H names n d keep T ω i sameGuest) (E.symm ▸ fit) lt f,E]

end BHPT.AtomPrep.PinMerge
