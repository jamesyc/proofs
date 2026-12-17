module
public import BHPT.PathCaseBankedRaw
public import BHPT.PathChestProjectionPools
public import BHPT.PathChestGateRetention

@[expose] public section

/-! The actual pre-D score of an E projection pool remains large:
the raw banked score loses only the measured edits before D and
one true vacancy factor per fixed root in D. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.SmallCore BHPT.Coins BHPT.Nibble Wire

variable {v g j : Nat}

def rawPool (Y : List (Fin v)) (nd : Y.Nodup) (a : Fin g) : RawStar v g :=
  ⟨Y,[(a,true)],nd,by simp⟩

theorem rawPool_eligible (Y : List (Fin v)) (nd : Y.Nodup) (a : Fin g)
    (colour : Fin v→Bool) (s : Bool) (G : Graph v) (free : Fin g→Fin v→Bool) :
    (rawPool Y nd a).bankCount (fun x => colour x==s) G free =
      (PathMenu.eligible G (k:=0) (fun _ => roleGate free colour a s) 0 Y).length := by
  rw [RawStar.bankCount,List.countP_eq_length_filter]
  apply congrArg List.length
  unfold PathMenu.eligible
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true_iff,RawStar.actualMask_spec,rawPool,roleGate,List.all_eq_true,
    List.mem_singleton]
  constructor
  · rintro ⟨co,adj,slot⟩
    exact ⟨⟨slot (a,true) rfl,co⟩,fun y hy => (adjBit_true ..).mpr (G.adj_symm (adj y hy))⟩
  · rintro ⟨⟨slot,co⟩,adj⟩
    exact ⟨co,fun y hy => G.adj_symm ((adjBit_true ..).mp (adj y hy)), by
      intro z h
      subst z
      exact slot⟩

theorem preD_pool_score_lower {S : Fin j→AtomTemplate v g}
    {d k : Nat} {Δ : Rat} (plan : MenuPlan S d k Δ)
    (Y : List (Fin v)) (nd : Y.Nodup) (a : Fin g)
    (colour : Fin v→Bool) (side : Bool) (G : Graph v) (free : Fin g→Fin v→Bool)
    (ω : RawAddress v g→Bool) (p : Rat) (s : Fin g→Rat) (z : Rat)
    (v0 : 0<v) (r u : Nat)
    (read : -z≤((rawPool Y nd a).bankCount (fun x => colour x==side)
      (rawGraph ω) (rawAllowed ω):Rat)*(v:Rat)⁻¹ -
      (rawPool Y nd a).bankForecast (fun x => colour x==side) p s)
    (edges : ∀ y∈Y,edgeIncidence y (Remove (rawGraph ω) G)+
      edgeIncidence y (Remove G (rawGraph ω))≤r)
    (slot : edits (List.finRange v) (rawAllowed ω a) (free a)≤u) :
    (((rawPool Y nd a).bankForecast (fun x => colour x==side) p s-z)*(v:Rat) -
      ((Y.length*r+u:Nat):Rat))*plan.τ^Y.length ≤
      (menu S G (roleGate free colour a side) Y).score (remain plan.T plan.w) := by
  let b := fun x => colour x==side
  let C := rawPool Y nd a
  have e := C.bank_edit b (rawGraph ω) G (rawAllowed ω) free r u edges
    (fun i m => by have eq := List.mem_singleton.mp m; subst i; exact slot)
  have c : C.bankCount b (rawGraph ω) (rawAllowed ω) ≤
      C.bankCount b G free+(Y.length*r+u) := by
    change C.bankCount b (rawGraph ω) (rawAllowed ω) ≤
      C.bankCount b G free+Y.length*r+1*u at e
    omega
  have cast := Rat.natCast_le_natCast.mpr c
  rw [Rat.natCast_add] at cast
  have vp := Rat.natCast_pos.mpr v0
  have first : (C.bankForecast b p s-z)*(v:Rat) ≤ (C.bankCount b (rawGraph ω) (rawAllowed ω):Rat) := by
    have w : C.bankForecast b p s-z≤(C.bankCount b (rawGraph ω) (rawAllowed ω):Rat)*(v:Rat)⁻¹ := by
      change -z≤(C.bankCount b (rawGraph ω) (rawAllowed ω):Rat)*(v:Rat)⁻¹-C.bankForecast b p s at read
      grind only
    have h := Rat.mul_le_mul_of_nonneg_right w (Rat.le_of_lt vp)
    rw [Rat.mul_assoc, Rat.inv_mul_cancel (v:Rat) (Rat.ne_of_gt vp), Rat.mul_one] at h
    exact h
  have low : (C.bankForecast b p s-z)*(v:Rat)-((Y.length*r+u:Nat):Rat) ≤
      ((PathMenu.eligible G (k:=0) (fun _ => roleGate free colour a side) 0 Y).length:Rat) := by
    have paid := rawPool_eligible Y nd a colour side G free
    change C.bankCount b G free = _ at paid
    rw [←paid]
    grind only
  have pow := Rat.le_of_lt (Rat.pow_pos (n:=Y.length) plan.τ0)
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right low pow)
    (menu_score_lower S G _ Y _ (Rat.le_of_lt plan.τ0)
      (fun x _ y _ h => plan.physical_survival (Edge.ofDistinct y x h)))

/-- The genuinely distinct opposite-bank pair with one paired index
is a legitimate two-root word on the raw tape. -/
theorem opposite_pair_forecast {b g : Nat} (L : SideLayout b) (i : Fin b) (a : Fin g)
    (bank : Fin (hostOrder b)→Bool) (p : Rat) (s : Fin g→Rat) :
    let C := rawPool [L.left.toFun i,L.right.toFun i] (by simp [L.separate]) a
    C.bankForecast bank p s =
      ((C.bankTargets bank).length:Rat)*(hostOrder b:Rat)⁻¹*(p^2*s a) := by
  simp only [rawPool,RawStar.bankForecast,List.length_cons,List.length_nil,List.map_cons,
    List.map_nil,List.prod_cons,List.prod_nil,Rat.mul_one,prescribedWeight]

def activeBank {b : Nat} (L : SideLayout b) (side : Bool) (x : Fin (hostOrder b)) : Bool :=
  decide (x∈(List.finRange b).map (FStock.named L side))

theorem opposite_pair_bank_size {b g : Nat} (L : SideLayout b) (i : Fin b) (a : Fin g)
    (side : Bool) :
    let C := rawPool [L.left.toFun i,L.right.toFun i] (by simp [L.separate]) a
    (C.bankTargets (activeBank L side)).length=b-1 := by
  let C := rawPool [L.left.toFun i,L.right.toFun i] (by simp [L.separate]) a
  let U := (List.finRange b).filter (fun x => x != i)
  let V := (C.bankTargets (activeBank L side)).map Subtype.val
  have nd : V.Nodup := by
    have p : (C.targets.attach.map Subtype.val).Nodup := by
      rw [List.attach_map_subtype_val]
      exact Hall.without_nodup (List.nodup_finRange _)
    exact List.pairwise_map.mpr ((List.pairwise_map.mp p).filter _)
  have dnd : (U.map (FStock.named L side)).Nodup :=
    List.pairwise_map.mpr (((List.nodup_finRange _).filter _).imp
      (fun ne eq => ne ((FStock.embed L side).injective eq)))
  have eq : V.Perm (U.map (FStock.named L side)) := by
    apply (List.perm_ext_iff_of_nodup nd dnd).mpr
    intro x
    constructor
    · rintro h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      obtain ⟨u,_,he⟩ := List.mem_map.mp (of_decide_eq_true (List.mem_filter.mp ha).2)
      refine List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩,he⟩
      apply bne_iff_ne.mpr
      intro e
      subst u
      have no := (Hall.mem_without.mp a.property).2
      apply no
      change a.val∈[L.left.toFun i,L.right.toFun i]
      rw [←he]
      cases side
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
    · intro h
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      have hne := bne_iff_ne.mp (List.mem_filter.mp hu).2
      have target : FStock.named L side u∈C.targets := by
        apply Hall.mem_without.mpr
        refine ⟨List.mem_finRange _,?_⟩
        intro h
        change FStock.named L side u∈[L.left.toFun i,L.right.toFun i] at h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        cases side
        · exact h.elim (fun e => hne (L.left.injective e)) (L.separate _ _)
        · exact h.elim (fun e => L.separate _ _ e.symm) (fun e => hne (L.right.injective e))
      refine List.mem_map.mpr ⟨⟨_,target⟩,List.mem_filter.mpr ⟨List.mem_attach _ _,?_⟩,rfl⟩
      unfold activeBank
      exact decide_eq_true (List.mem_map.mpr ⟨u,List.mem_finRange _,rfl⟩)
  have q := eq.length_eq
  simp only [V,List.length_map] at q
  have p := Hall.perm_without (List.nodup_finRange b)
    (by simp : ([i] : List (Fin b)).Nodup)
    (fun x _ => List.mem_finRange x)
  have u : U=Hall.without (List.finRange b) [i] := by
    unfold U Hall.without
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp
  have p' := p.length_eq
  rw [←u,List.length_append,List.length_finRange] at p'
  change (C.bankTargets (activeBank L side)).length=b-1
  simp only [List.length_singleton] at p'
  omega

theorem opposite_pair_active_forecast {b g : Nat} (L : SideLayout b) (i : Fin b) (a : Fin g)
    (side : Bool) (p : Rat) (s : Fin g→Rat) :
    let C := rawPool [L.left.toFun i,L.right.toFun i] (by simp [L.separate]) a
    C.bankForecast (activeBank L side) p s =
      ((b-1:Nat):Rat)*(hostOrder b:Rat)⁻¹*(p^2*s a) := by
  dsimp only
  rw [opposite_pair_forecast,opposite_pair_bank_size]

section CatalogueObstruction
open Engine
variable {b : Nat}

def rootIndex : Literal b j → Option (Fin b)
  | .side p => some p.base
  | .cross x _ => some x
  | .mask _ _ | .task _ => none

theorem required_root_indices {W : List (Literal b j)} (h : Required W) :
    (W.filterMap rootIndex).Nodup := by
  have roots (c : Engine.Role) (B : List (Site b)) :
      (B.map (aimed (j:=j) c)).filterMap rootIndex=B.map Prod.snd := by
    induction B with
    | nil => rfl
    | cons u B ih =>
      rcases u with ⟨r,z⟩
      cases c <;> cases r <;> simp [aimed,rootIndex,ih]
  obtain ⟨c,B,good,w⟩ := h
  rcases w with rfl|⟨a,_,rfl⟩
  · rw [roots]; exact good.2.1
  · have e : rootIndex (guestWord (b:=b) a c) = none := by cases c <;> rfl
    unfold mixedWord
    rw [List.filterMap_cons,e,roots]; exact good.2.1

theorem opposite_pair_word_missing (s : Bool) (x : Fin b) :
    ¬Required ([.side ⟨s,x,false⟩,.cross x (!s)] : List (Literal b j)) := by
  intro h
  have q := required_root_indices h
  simp [rootIndex] at q

end CatalogueObstruction

end BHPT.PathCase.StageG
