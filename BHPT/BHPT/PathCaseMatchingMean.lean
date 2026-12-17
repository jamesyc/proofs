module
public import BHPT.PathCaseUniformPair
public import BHPT.PathChestJointOrientation
public import BHPT.PathCaseRelabel

@[expose] public section

/-! Exact product calibration for the actual uniform draw on the
physical post-B palette. Conditional on an unordered matching the
orientation center need not equal this full-permutation mean. -/
namespace BHPT.PathCase.Relabel
open AtomPrep.PinSample Coins Nibble BHPT.SmallCore
variable {α : Type} [DecidableEq α]

def pairAt (Q : α → α → Bool) (j k : Nat) (W : List α) : Bool :=
  match W[j]?,W[k]? with
  | some x,some y => Q x y
  | _,_ => false

def pairAddresses (A : List α) := A.flatMap fun x => (A.erase x).map (fun y => (x,y))

theorem pairAddresses_mem {A : List α} (nd : A.Nodup) (x y : α) :
    (x,y) ∈ pairAddresses A ↔ x∈A ∧ y∈A ∧ x≠y := by
  simp only [pairAddresses,List.mem_flatMap,List.mem_map,Prod.mk.injEq,
    exists_eq_right_right]
  constructor
  · rintro ⟨ha,hc⟩
    exact ⟨ha,List.mem_of_mem_erase hc,fun e => nd.not_mem_erase (e.symm ▸ hc)⟩
  · rintro ⟨hx,hy,hxy⟩
    exact ⟨hx,(List.mem_erase_of_ne hxy.symm).mpr hy⟩

theorem pairAddresses_nodup {A : List α} (nd : A.Nodup) :
    (pairAddresses A).Nodup := by
  induction A with
  | nil => simp [pairAddresses]
  | cons a A ih =>
    -- Keep the palette fixed while handling different first coordinates.
    have aux (T : List α) (tn : T.Nodup) :
        (T.flatMap (fun x => ((a::A).erase x).map (fun y => (x,y)))).Nodup := by
      induction T with
      | nil => simp
      | cons z T hT =>
        obtain ⟨nz,nt⟩ := List.nodup_cons.mp tn
        rw [List.flatMap_cons,List.nodup_append]
        refine ⟨List.pairwise_map.mpr (((nd.erase z)).imp ?_),hT nt,?_⟩
        · intro x y ne eq
          exact ne (congrArg Prod.snd eq)
        · intro p hp q hq eq
          obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
          obtain ⟨k,hk,hk'⟩ := List.mem_flatMap.mp hq
          obtain ⟨y,_,rfl⟩ := List.mem_map.mp hk'
          have e : z=k := congrArg Prod.fst eq
          exact nz (e.symm ▸ hk)
    exact aux (a::A) nd

private theorem pair_value {A W : List α} (nd : A.Nodup) (wn : W.Nodup)
    (sub : W⊆A) {j k : Nat} (order : j<k) (live : k<W.length) (Q : α→α→Bool) :
    indicator (pairAt Q j k W) =
      (((pairAddresses A).filter (fun p => Q p.1 p.2)).map
        (fun p => atSlot p.1 j W * atSlot p.2 k W)).sum := by
  have jlive : j < W.length := by omega
  let x := W[j]
  let y := W[k]
  have xj : W[j]? = some x := List.getElem?_eq_getElem jlive
  have yk : W[k]? = some y := List.getElem?_eq_getElem live
  have xy : x≠y := fun eq => (Nat.ne_of_lt order) ((List.Nodup.getElem_inj wn).mp eq)
  have h (p : α×α) : atSlot p.1 j W * atSlot p.2 k W = indicator (decide (p=(x,y))) := by
    rcases p with ⟨u,v⟩
    by_cases e : u=x <;> by_cases f : v=y <;>
      simp [atSlot,xj,yk,indicator,Prod.mk.injEq,e,f,eq_comm]
  rw [List.map_congr_left (fun p _ => h p),sum_events]
  let M := (pairAddresses A).filter (fun p => Q p.1 p.2)
  have hit : (x,y) ∈ M ↔ Q x y = true := by
    have hx : x∈A := sub (List.getElem_mem jlive)
    have hy : y∈A := sub (List.getElem_mem live)
    exact ⟨fun h => (List.mem_filter.mp h).2,fun h =>
      List.mem_filter.mpr ⟨(pairAddresses_mem nd x y).mpr ⟨hx,hy,xy⟩, h⟩⟩
  have e : (M.filter fun p => decide (p=(x,y))).Perm (if Q x y then [(x,y)] else []) := by
    apply (List.perm_ext_iff_of_nodup ((pairAddresses_nodup nd).filter _ |>.filter _) ?_).mpr
    · intro z
      by_cases q : Q x y = true
      · simp only [q,ite_true,List.mem_singleton,List.mem_filter,decide_eq_true_eq]
        constructor
        · exact And.right
        · intro r
          subst z
          exact ⟨List.mem_filter.mp (hit.mpr q),rfl⟩
      · simp only [Bool.eq_false_iff.mpr q,Bool.false_eq_true,ite_false,List.not_mem_nil,
          List.mem_filter,decide_eq_true_eq]
        refine ⟨?_,False.elim⟩
        rintro ⟨ha,rfl⟩
        exact q ha.2
    · cases Q x y <;> simp
  rw [List.countP_eq_length_filter,show pairAt Q j k W=Q x y by simp [pairAt,xj,yk]]
  change indicator (Q x y)=((M.filter fun p => decide (p=(x,y))).length:Rat)
  rw [e.length_eq]
  cases Q x y <;> rfl

/-- A specific ordered slot pair sees precisely all ordered distinct
physical addresses, including the finite-population diagonal correction. -/
theorem pairAt_mean (A : List α) {n j k : Nat} (nd : A.Nodup) (fit : n≤A.length)
    (order : j<k) (live : k<n) (Q : α→α→Bool) :
    takeMean A n (fun W => indicator (pairAt Q j k W)) =
      ((pairAddresses A).countP (fun p => Q p.1 p.2):Rat) *
        ((A.length:Rat)⁻¹ * (((A.length-1:Nat):Rat)⁻¹)) := by
  let M := (pairAddresses A).filter (fun p => Q p.1 p.2)
  rw [uniform_agreement A n nd fit (g := fun W =>
    (M.map fun p => atSlot p.1 j W * atSlot p.2 k W).sum)
    (fun X len xn sub => pair_value nd xn sub order (by omega) Q)]
  rw [uniform_sum,List.map_congr_left (fun p hp => ?_),rat_sum_const]
  · rw [List.countP_eq_length_filter]
  · have r := (pairAddresses_mem nd p.1 p.2).mp ((List.mem_filter.mp hp).1)
    exact slots_uniform_pair A n j k nd fit order live r.1 r.2.1 r.2.2


private theorem erase_count_add (A : List α) (p : α→Bool) {x : α} (mem : x∈A) :
    (A.erase x).countP p + (if p x then 1 else 0) = A.countP p := by
  induction A with
  | nil => cases mem
  | cons a A ih =>
    by_cases e : a=x
    · subst a
      cases h : p x <;> simp [h]
    · have h := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm e))
      rw [List.erase_cons_tail (fun h => e (beq_iff_eq.mp h))]
      simp only [List.countP_cons]
      omega

/-- Count the exact legal pairs for a product of two frozen label sets.
The diagonal loss is the overlap, not an independence error. -/
theorem pairAddresses_product (A : List α) (p q : α→Bool) :
    ((pairAddresses A).countP (fun e => p e.1 && q e.2):Rat) =
      (A.countP p:Rat)*(A.countP q:Rat) - (A.countP (fun x => p x && q x):Rat) := by
  have each (x : α) (hx : x∈A) :
      (((A.erase x).map (fun y => (x,y))).countP (fun e => p e.1 && q e.2):Rat) =
        (A.countP q:Rat)*indicator (p x)-indicator (p x && q x) := by
    rw [List.countP_map]
    have e := congrArg (fun u : Nat => (u:Rat)) (erase_count_add A q hx)
    simp only [Rat.natCast_add] at e
    cases px : p x <;> cases qx : q x <;>
      simp [Function.comp_def,px,qx,indicator,Rat.sub_eq_add_neg] at e ⊢ <;> grind
  have flat (T : List α) (F : α→List Rat) : (T.flatMap F).sum = (T.map fun x => (F x).sum).sum := by
    induction T with
    | nil => rfl
    | cons x T ih => simp [List.flatMap_cons,List.sum_append,ih]
  rw [←sum_events,pairAddresses,List.map_flatMap,flat]

  have e : (A.map (fun x => (((A.erase x).map (fun y => (x,y))).map
      (fun e => indicator (p e.1 && q e.2))).sum)).sum =
      (A.map (fun x => (A.countP q:Rat)*indicator (p x)-indicator (p x && q x))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    simpa only [sum_events] using each x hx
  rw [e,rat_sum_map_sub,rat_sum_map_scale,sum_events,sum_events,Rat.mul_comm (A.countP q:Rat)]

/-- Fixed frozen adjacency/mask queries are admissible without any
independence between the physical sets. The scale here is 2b active
labels (the already removed special vertex is not in the palette). -/
theorem paired_product_center (A : List α) (b : Nat) (nd : A.Nodup)
    (len : A.length=2*b) (p q : α→Bool) :
    takeMean A (2*b) (fun W => ((List.finRange b).map fun i =>
      indicator (pairAt (fun x y => p x && q y) (2*i.val) (2*i.val+1) W)).sum) =
      (b:Rat) * ((A.countP p:Rat)*(A.countP q:Rat) -
          (A.countP (fun x => p x && q x):Rat)) *
        ((A.length:Rat)⁻¹ * (((A.length-1:Nat):Rat)⁻¹)) := by
  rw [uniform_sum]
  have per (i : Fin b) : takeMean A (2*b) (fun W =>
      indicator (pairAt (fun x y => p x && q y) (2*i.val) (2*i.val+1) W)) =
      ((A.countP p:Rat)*(A.countP q:Rat)-(A.countP (fun x => p x && q x):Rat)) *
        ((A.length:Rat)⁻¹ * (((A.length-1:Nat):Rat)⁻¹)) := by
    rw [pairAt_mean A nd (by omega) (by omega) (by have h:=i.isLt; omega),pairAddresses_product]
  rw [List.map_congr_left (fun i _ => per i),rat_sum_const,List.length_finRange,Rat.mul_assoc]


def permIndexScore (b : Nat) (Q : α→α→Bool) (W : List α) : Rat :=
  ((List.finRange b).map fun i => indicator (pairAt Q (2*i.val) (2*i.val+1) W)).sum

private def permIndexPair {b : Nat} {W : List α} (len : W.length=2*b) (i : Fin b) : α×α :=
  (W[2*i.val]'(by have h := i.isLt; omega), W[2*i.val+1]'(by have h := i.isLt; omega))

omit [DecidableEq α] in
private theorem permIndexScore_count {b : Nat} {W : List α} (len : W.length=2*b) (Q : α→α→Bool) :
    permIndexScore b Q W =
      (((List.finRange b).map (permIndexPair len)).countP (fun e => Q e.1 e.2):Rat) := by
  rw [List.countP_map,←sum_events]
  unfold permIndexScore
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have h := i.isLt
  simp [pairAt,permIndexPair,List.getElem?_eq_getElem (by omega : 2*i.val<W.length),
    List.getElem?_eq_getElem (by omega : 2*i.val+1<W.length)]

/-- Sharing a physical label forces the same slot pair, even when it
appears in different positions in the two expressions. -/
private theorem touching_unique {b : Nat} {W : List α} (len : W.length=2*b)
    (nd : W.Nodup) (u : α) (i j : Fin b)
    (hi : contains u (permIndexPair len i)=true) (hj : contains u (permIndexPair len j)=true) :
    i=j := by
  have hi := of_decide_eq_true hi
  have hj := of_decide_eq_true hj
  simp only [permIndexPair] at hi hj
  apply Fin.ext
  rcases hi with h|h <;> rcases hj with k|k <;>
    have e := nd.getElem_inj.mp (h.symm.trans k) <;> omega

private theorem occurrence_once {b : Nat} {W : List α} (len : W.length=2*b)
    (nd : W.Nodup) (u : α) :
    ((List.finRange b).map (permIndexPair len)).countP (contains u)≤1 := by
  rw [List.countP_map,List.countP_eq_length_filter]
  apply BHPT.TerminalMoments.singleton_count_by_unique _ (List.nodup_finRange _)
  intro x y _ _ hx hy
  exact touching_unique len nd u x y hx hy

/-- A single transposition in a uniform active-label draw affects at
most the two actual paired positions, regardless of query overlaps. -/
theorem perm_index_width (A : List α) (b : Nat) (Q : α→α→Bool) :
    Width A (2*b) (permIndexScore b Q) 2 := by
  intro W len nd _ u _ v _
  have mlen : (W.map (exchange u v)).length = 2*b := by simpa only [List.length_map]
  rw [permIndexScore_count len,permIndexScore_count mlen]
  have tr : (List.finRange b).map (permIndexPair mlen) =
      ((List.finRange b).map (permIndexPair len)).map (changedPair u v) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    simp [permIndexPair,changedPair]
  rw [tr]
  let P := (List.finRange b).map (permIndexPair len)
  have w := paired_count_width P (fun e => Q e.1 e.2) u v
  have h := occurrence_once len nd u
  have k := occurrence_once len nd v
  have q : (P.countP (fun e => Q e.1 e.2))≤
      (P.map (changedPair u v)).countP (fun e => Q e.1 e.2)+2 := by
    dsimp only [P] at w ⊢
    omega
  have r : (P.map (changedPair u v)).countP (fun e => Q e.1 e.2)≤
      P.countP (fun e => Q e.1 e.2)+2 := by
    dsimp only [P] at w ⊢
    omega
  exact ⟨by simpa only [P,Rat.natCast_add,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr q,
    by simpa only [P,Rat.natCast_add,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr r⟩

/-- Genuine conditional comparison on the original draw: no independent
resampling after revealing the prefix. -/
theorem perm_index_next_width (P A whole : List α) (b r : Nat) (Q : α→α→Bool)
    (pd : P.Nodup) (ad : A.Nodup) (pre : P⊆whole) (available : A⊆whole)
    (apart : ∀ a∈A,a∉P) (fit : r+1≤A.length) (size : P.length+(r+1)=2*b)
    {u v : α} (hu : u∈A) (hv : v∈A) :
    Close (nextMean A P r (permIndexScore b Q) u) (nextMean A P r (permIndexScore b Q) v) 2 := by
  apply next_width P A whole r _ 2 pd ad pre available apart fit _ hu hv
  rw [size]
  exact perm_index_width whole b Q


/-- The actual permutation is a concrete SideLayout after deleting
the special site. Pair indices name consecutive draws. -/
def layoutOfDraw {b : Nat} (o : Fin (hostOrder b)) (W : List (Fin (hostOrder b)))
    (len : W.length=2*b) (nd : W.Nodup) (out : o∉W) (cover : ∀ x, x≠o → x∈W) : SideLayout b where
  left := ⟨fun i => (permIndexPair len i).1, fun {i j} e => by
    have h : 2*i.val=2*j.val := nd.getElem_inj.mp e
    exact Fin.ext (by omega)⟩
  right := ⟨fun i => (permIndexPair len i).2, fun {i j} e => by
    have h : 2*i.val+1=2*j.val+1 := nd.getElem_inj.mp e
    exact Fin.ext (by omega)⟩
  special := o
  separate := by
    intro i j e
    have h : 2*i.val=2*j.val+1 := nd.getElem_inj.mp e
    omega
  left_active := fun i e => out (e ▸ List.getElem_mem (l:=W) _)
  right_active := fun i e => out (e ▸ List.getElem_mem (l:=W) _)
  exhaustive x := by
    by_cases e : x=o
    · exact .inl e
    · obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (cover x e)
      have u : i/2<b := by omega
      by_cases parity : i%2=0
      · exact .inr (.inl ⟨⟨i/2,u⟩,by
          change W[2*(i/2)] = x
          apply Option.some.inj
          rw [←List.getElem?_eq_getElem (by omega : 2*(i/2)<W.length),
            show 2*(i/2)=i by omega,List.getElem?_eq_getElem hi,eq]⟩)
      · exact .inr (.inr ⟨⟨i/2,u⟩,by
          change W[2*(i/2)+1] = x
          apply Option.some.inj
          rw [←List.getElem?_eq_getElem (by omega : 2*(i/2)+1<W.length),
            show 2*(i/2)+1=i by omega,List.getElem?_eq_getElem hi,eq]⟩)

theorem orientation_center_from_draw {b : Nat} (o : Fin (hostOrder b))
    (W : List (Fin (hostOrder b))) (len : W.length=2*b)
    (nd : W.Nodup) (out : o∉W) (cover : ∀ x, x≠o → x∈W)
    (Q : Fin (hostOrder b) → Fin (hostOrder b) → Bool) :
    StageG.ConditionalBanks.pairCenter (layoutOfDraw o W len nd out cover) Q =
      (permIndexScore b Q W+permIndexScore b (fun x y => Q y x) W)/2 := by
  rw [permIndexScore_count len,permIndexScore_count len,List.countP_map,List.countP_map]
  simp only [StageG.ConditionalBanks.pairCenter]
  rfl

end BHPT.PathCase.Relabel
