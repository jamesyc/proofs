module
public import BHPT.PathCaseJ1MateBase

@[expose] public section

/-! Inspect only the other endpoint in each frozen J1 incident
occurrence. Counting the center itself as an observable gives a
whole-degree exchange jump, so it is deliberately not scored. -/

namespace BHPT.PathCase.StageG.J1Census
open BHPT.Coins BHPT.Nibble BHPT.AtomPrep.PinSample BHPT.SmallCore Relabel Engine
open StageG.ConditionalBanks

variable {b g n : Nat}
local notation "V" => Fin (hostOrder b)

def other (B : List (V×V)) (x : V) : List V := (star B x).map Prod.snd

private def loops (U : List V) : List (V×V) := U.map fun y => (y,y)

def mateScore (B : List (V×V)) (x : V) (W : List V) : Rat :=
  endpointScore b (loops (other B x)) false false W

theorem mate_score (B : List (V×V)) (x : V) (W : List V) :
    mateScore B x W = ((other B x).countP (onSide b W false):Rat) := by
  unfold mateScore loops endpointScore
  rw [List.countP_map]
  apply congrArg (fun y : Nat => (y:Rat))
  apply List.countP_congr
  intro y _
  simp [endpointBit]

theorem mate_multiplicity (B : List (V×V)) (x y : V) (ne : x≠y) :
    (other B x).countP (fun z => decide (z=y)) =
      B.countP (fun p => decide ((p.1=x ∧ p.2=y) ∨ (p.1=y ∧ p.2=x))) := by
  unfold other star
  rw [List.countP_map,List.countP_map,List.countP_filter]
  apply List.countP_congr
  rintro ⟨a,c⟩ _
  dsimp only [Function.comp_def]
  by_cases h : x=a
  · subst a
    simp [ne]
  · by_cases k : x=c
    · subst c
      simp [h,Ne.symm h,ne]
    · simp [h,k,Ne.symm h,Ne.symm k]

theorem mate_not_center (B : List (V×V)) (apart : ∀ e∈B,e.1≠e.2) (x : V) :
    x∉other B x := by
  intro h
  obtain ⟨p,hp,e⟩ := List.mem_map.mp h
  obtain ⟨hx,h⟩ := star_origin hp
  rcases h with h | h
  · exact apart p h (hx.trans e.symm)
  · exact apart (p.2,p.1) h (e.trans hx.symm)

theorem mate_width (A : List V) (B : List (V×V)) (x : V) (M : Nat)
    (apart : ∀ e∈B,e.1≠e.2)
    (cap : ∀ y∈A,y≠x →
      B.countP (fun p => decide ((p.1=x ∧ p.2=y) ∨ (p.1=y ∧ p.2=x)))≤M) :
    Width A (2*b) (mateScore B x) ((2*M:Nat):Rat) := by
  apply endpoint_width
  intro y hy
  have eq : (loops (other B x)).countP (contains y)=
      (other B x).countP (fun z => decide (z=y)) := by
    rw [loops,List.countP_map]
    apply List.countP_congr
    intro q _
    simp [contains,eq_comm]
  rw [eq]
  by_cases h : x=y
  · subst y
    have z : (other B x).countP (fun z => decide (z=x))=0 :=
      List.countP_eq_zero.mpr (fun z hz e => mate_not_center B apart x
        ((of_decide_eq_true e) ▸ hz))
    rw [z]
    exact Nat.zero_le M
  · rw [mate_multiplicity B x y h]
    exact cap y hy (Ne.symm h)

private theorem side_indicator {W : List V} (len : W.length=2*b) (nd : W.Nodup)
    (s : Bool) (x : V) :
    indicator (onSide b W s x) = ((List.finRange b).map fun i => atSlot x (sideSlot s i.val) W).sum := by
  let p := fun i : Fin b => decide (W[sideSlot s i.val]?=some x)
  unfold atSlot
  rw [show (fun i : Fin b => indicator (decide (W[sideSlot s i.val]?=some x))) =
    fun i => indicator (p i) from rfl,sum_events,List.countP_eq_length_filter]
  have cap : ((List.finRange b).filter p).length≤1 := by
    apply BHPT.TerminalMoments.singleton_count_by_unique _ (List.nodup_finRange _)
    intro i j _ _ hi hj
    have w₁ : sideSlot s i.val<W.length := by
      have e := i.isLt
      cases s <;> simp [sideSlot] <;> omega
    have w₂ : sideSlot s j.val<W.length := by
      have e := j.isLt
      cases s <;> simp [sideSlot] <;> omega
    have e : W[sideSlot s i.val]=W[sideSlot s j.val] := by
      have h₁ := of_decide_eq_true hi
      have h₂ := of_decide_eq_true hj
      simpa only [List.getElem?_eq_getElem w₁,List.getElem?_eq_getElem w₂,Option.some.injEq] using h₁.trans h₂.symm
    have d := nd.getElem_inj.mp e
    apply Fin.ext
    cases s <;> simp [sideSlot] at d <;> omega
  let S := (List.finRange b).filter p
  have on : onSide b W s x=true ↔ S≠[] := by
    change (List.finRange b).any p=true ↔ S≠[]
    rw [List.any_eq_true]
    constructor
    · rintro ⟨i,hi,hp⟩
      exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hi,hp⟩ : i∈S)
    · intro h
      cases e : S with
      | nil => exact False.elim (h e)
      | cons i T =>
        have m : i∈S := by simp [e]
        exact ⟨i,(List.mem_filter.mp m).1,(List.mem_filter.mp m).2⟩
  have n : S.length≤1 := cap
  change indicator (onSide b W s x)=(S.length:Rat)
  cases e : onSide b W s x
  · have no : S=[] := Classical.byContradiction fun h => by have j := on.mpr h; simp [e] at j
    simp [no,indicator]
  · have ne := on.mp e
    have pos := List.length_pos_iff.mpr ne
    have one : S.length=1 := by omega
    simp [one,indicator]

theorem one_side_mean (A : List V) (nd : A.Nodup) (len : A.length=2*b)
    (b0 : 0<b) (s : Bool) (x : V) (hx : x∈A) :
    takeMean A (2*b) (fun W => indicator (onSide b W s x)) = 1/2 := by
  rw [uniform_agreement A (2*b) nd (by omega)
    (fun _ h hd _ => side_indicator h hd s x),uniform_sum]
  have loc (i : Fin b) : sideSlot s i.val<2*b := by
    have e := i.isLt
    cases s <;> simp [sideSlot] <;> omega
  rw [List.map_congr_left (fun i _ => slot_uniform A (2*b) (sideSlot s i.val) nd (by omega) (loc i) hx),
     rat_sum_const,List.length_finRange,len,Rat.natCast_mul,Rat.natCast_ofNat,
     Rat.inv_mul_rev,←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr b0)),
     Rat.one_mul,Rat.div_def,Rat.one_mul]

theorem mate_mean (A : List V) (B : List (V×V)) (x : V) (nd : A.Nodup)
    (len : A.length=2*b) (b0 : 0<b) (live : ∀ e∈B,e.1∈A ∧ e.2∈A) :
    takeMean A (2*b) (mateScore B x) = ((star B x).length:Rat)/2 := by
  have q (y : V) (hy : y∈other B x) : y∈A := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    rcases (star_origin hp).2 with h | h
    · exact (live p h).2
    · exact (live (p.2,p.1) h).1
  have e : mateScore B x = fun W =>
      ((other B x).map fun y => indicator (onSide b W false y)).sum := by
    funext W
    rw [mate_score, sum_events]
  rw [e,uniform_sum,List.map_congr_left fun y hy => one_side_mean A nd len b0 false y (q y hy),
    rat_sum_const,Rat.div_def,Rat.one_mul]
  simp only [other,List.length_map,Rat.div_def]

private theorem split_requests (B : List (V×V)) (side : V→Bool) (x : V) (k : Bool) :
    requestsOn side x k B+requestsOn side x (!k) B=(star B x).length := by
  rw [←star_requests,←star_requests]
  induction star B x with
  | nil => rfl
  | cons p L ih =>
    simp only [List.countP_cons,List.length_cons]
    have e : (if decide (side p.2 = (if k then side x else !side x)) then 1 else 0) +
      (if decide (side p.2 = (if !k then side x else !side x)) then 1 else 0) = 1 := by
      cases k <;> cases a : side p.2 <;> cases u : side x <;> simp
    omega

section ActualDraw
variable (o : Fin (hostOrder b)) (W : List (Fin (hostOrder b)))
    (len : W.length=2*b) (nd : W.Nodup) (out : o∉W) (cover : ∀ x,x≠o→x∈W)

theorem mate_observed (B : List (V×V)) (side : V → Bool)
    (sl : ∀ i, side ((layoutOfDraw o W len nd out cover).left.toFun i) = false)
    (sr : ∀ i, side ((layoutOfDraw o W len nd out cover).right.toFun i) = true)
    (active : ∀ p∈B,p.1≠o ∧ p.2≠o) (x : V) :
    mateScore B x W = (requestsOn side x (!side x) B:Rat) := by
  rw [mate_score,←star_requests]
  apply congrArg (fun n : Nat => (n:Rat))
  unfold other
  rw [List.countP_map]
  apply List.countP_congr
  intro p hp
  change onSide b W false p.2=true ↔ _
  have hp' := (long_star_live o B x active p hp).2
  rw [onSide_layout o W len nd out cover false p.2,bank_spec side sl sr false p.2 hp']
  have h : (if !side x then side x else !side x)=false := by
    cases side x <;> rfl
  rw [h]

/-- Test the other endpoint in just the fixed false bank. The actual side
of the center tells whether this is the same- or opposite-bank count;
the other count is the exact complement on the identical occurrence list. -/
theorem near_of_mate_score (B : List (V×V)) (side : V → Bool)
    (sl : ∀ i, side ((layoutOfDraw o W len nd out cover).left.toFun i) = false)
    (sr : ∀ i, side ((layoutOfDraw o W len nd out cover).right.toFun i) = true)
    (active : ∀ p∈B,p.1≠o ∧ p.2≠o) (x : V) (k : Bool) {z : Rat}
    (paid : Near (mateScore B x W) ((star B x).length/2:Rat) z) :
    Near (requestsOn side x k B:Rat) ((star B x).length/2:Rat) z := by
  rw [mate_observed o W len nd out cover B side sl sr active x] at paid
  by_cases e : k = !side x
  · simpa only [e] using paid
  · have h : (!k) = (!side x) := by
      cases k <;> cases c : side x <;> simp [c] at e ⊢
    have sum := congrArg (fun n : Nat => (n:Rat)) (split_requests B side x k)
    simp only [h,Rat.natCast_add] at sum
    have h₂ : ((star B x).length/2:Rat)*2=((star B x).length:Rat) :=
      Rat.div_mul_cancel (by decide)
    obtain ⟨u,d⟩ := paid
    exact ⟨by grind only,by grind only⟩

theorem after_C_mate_stars (B R : List (V×V))
    (J : FProgram (hostOrder b) g n) (row : (B.map canon).Perm ((requestsOf J++R).map canon))
    (side : V→Bool)
    (sl : ∀ i, side ((layoutOfDraw o W len nd out cover).left.toFun i) = false)
    (sr : ∀ i, side ((layoutOfDraw o W len nd out cover).right.toFun i) = true)
    (active : ∀ p∈B,p.1≠o ∧ p.2≠o)
    {z long rawErr drop : Rat}
    (raw : ∀ x≠o, Near ((star B x).length:Rat) (2*long) rawErr)
    (spent : ∀ x≠o, ((star R x).length:Rat)≤drop)
    (paid : ∀ x≠o, Near (mateScore B x W) ((star B x).length/2:Rat) z) :
    let err := z+rawErr/2+drop
    (∀ c i k, Near (requestsOn side (FStock.named (layoutOfDraw o W len nd out cover) c i) k
        (requestsOf J):Rat) long err) ∧
    (∀ c, Near (longDiag J side c:Rat) ((n:Rat)/4) ((b:Rat)*err)) := by
  let L := layoutOfDraw o W len nd out cover
  have near (x : V) (h : x≠o) (k : Bool) :
      Near (requestsOn side x k (requestsOf J):Rat) long (z+rawErr/2+drop) := by
    have m := near_of_mate_score o W len nd out cover B side sl sr active x k (paid x h)
    have a := (raw x h).scale (by rw [Rat.div_def,Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.mpr (by decide)) : 0≤(1/2:Rat))
    have a' : Near ((star B x).length/2:Rat) long (rawErr/2) := by
      rw [show (1/2:Rat)*(2*long)=long by
        rw [←Rat.mul_assoc,Rat.div_mul_cancel (by decide),Rat.one_mul]] at a
      simpa only [Rat.div_def,Rat.one_mul, Rat.mul_comm] using a
    obtain ⟨u,d⟩ := m.combine a'
    have e := congrArg (fun x : Nat => (x:Rat)) (removed_inventory B R J row side x k)
    simp only [Rat.natCast_add] at e
    have p : (requestsOn side x k R:Rat)≤drop := by
      rw [←star_requests]
      exact Rat.le_trans (Rat.natCast_le_natCast.mpr List.countP_le_length) (spent x h)
    have p0 : 0≤(requestsOn side x k R:Rat) := Rat.natCast_nonneg
    exact ⟨by grind only,by grind only⟩
  have xlive (c : Bool) (i : Fin b) : FStock.named L c i≠o := by
    cases c
    · exact L.left_active i
    · exact L.right_active i
  have jlive : ∀ a, (J.ends a).1 ≠ L.special ∧ (J.ends a).2 ≠ L.special := by
    intro a
    have mem : J.ends a ∈ requestsOf J := List.mem_map.mpr ⟨a,List.mem_finRange a,rfl⟩
    have st : canon (J.ends a) ∈ (requestsOf J++R).map canon :=
      List.mem_map.mpr ⟨_,List.mem_append_left R mem,rfl⟩
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp (row.symm.subset st)
    have e := (canon_live p o).mpr (active p hp)
    rw [eq] at e
    exact (canon_live (J.ends a) o).mp e
  exact ⟨fun c i k => near _ (xlive c i) k,
    fun c => long_diag_of_star J side sl sr jlive (fun s i k => near _ (xlive s i) k) c⟩

end ActualDraw

end BHPT.PathCase.StageG.J1Census
