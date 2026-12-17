module
public import BHPT.AtomHubIncidenceRoster
public import BHPT.AtomTupleCounting

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Binary
variable {v g : Nat}

def hostPinLoad (H : List (HubPlacement v g)) (x : Fin v) : Nat :=
  (H.map fun h => if h.site=x then h.pins else 0).sum

theorem host_load_push (H : List (HubPlacement v g)) (h : HubPlacement v g) (x : Fin v) :
    hostPinLoad (h::H) x=hostPinLoad H x+(if h.site=x then h.pins else 0) := by
  unfold hostPinLoad
  rw [List.map_cons,List.sum_cons,Nat.add_comm]

private theorem nat_sum_swap (A : List α) (B : List β) (t : α→β→Nat) :
    (A.map (fun a => (B.map (t a)).sum)).sum=
      (B.map (fun b => (A.map fun a => t a b).sum)).sum := by
  induction A with
  | nil =>
    have e : (B.map fun _ => (0:Nat)).sum=0 := by
      induction B with
      | nil => rfl
      | cons b B ih => simp only [List.map_cons,List.sum_cons,Nat.zero_add,ih]
    simpa only [List.map_nil,List.sum_nil] using e.symm
  | cons a A ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,←Graph.sum_map_add]

theorem host_load_total (H : List (HubPlacement v g)) :
    ((List.finRange v).map (hostPinLoad H)).sum=(H.map HubPlacement.pins).sum := by
  unfold hostPinLoad
  rw [nat_sum_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  have e : (fun x => if h.site=x then h.pins else 0)=
      fun x => if decide (h.site=x) then h.pins else 0 := by funext x; simp
  rw [e]
  have p : ((List.finRange v).filter (fun x => decide (h.site=x))).Perm [h.site] :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
      (fun x => by simp [Eq.comm])
  rw [AtomPrep.sum_if_const_nat,List.countP_eq_length_filter,p.length_eq]
  simp

private theorem nat_sum_map_perm (L R : List α) (f : α→Nat) (p : L.Perm R) :
    (L.map f).sum=(R.map f).sum := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap x y L => simp only [List.map_cons,List.sum_cons]; omega
  | trans p q h₁ h₂ => exact h₁.trans h₂

private theorem min_count_sum (L : List α) (f : α→Nat) (w : Nat) (lo : ∀ x∈L,w≤f x) :
    L.length*w≤(L.map f).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have a := ih (fun y hy => lo y (List.mem_cons_of_mem _ hy))
    have b := lo x (List.mem_cons_self ..)
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Integer least-current-load host placement. Admission is a
literal forbidden list; repeated forbidden reasons do not count
against the same host twice. -/
theorem choose_hub_minimum (load : Fin v→Nat) (forbid : List (Fin v)) (B : Nat)
    (enough : ((List.finRange v).map load).sum<(v-forbid.length)*(B+1)) :
    ∃ x, x∉forbid ∧ load x≤B ∧ ∀ y,y∉forbid→load x≤load y := by
  let good (x : Fin v) := decide (x∉forbid)
  let L := (List.finRange v).filter good
  have cut : ((List.finRange v).filter (fun x => !good x)).length≤forbid.length := by
    apply List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _)
    intro x hx
    have a := (List.mem_filter.mp hx).2
    simpa [good] using a
  have σ := (List.filter_append_perm good (List.finRange v)).length_eq
  rw [List.length_append,List.length_finRange] at σ
  have gL : v-forbid.length≤L.length := by
    change L.length+((List.finRange v).filter (fun x => !good x)).length=v at σ
    omega
  have positions : 0<v-forbid.length := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.zero_mul] at enough; omega)
  have ne : L.map load≠[] := by
    intro z
    have t := congrArg List.length z
    simp only [List.length_map,List.length_nil] at t
    omega
  let m := (L.map load).min ne
  have mm : m∈L.map load := List.min_mem ne
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp mm
  have least : ∀ y,y∈L→load x≤load y := by
    intro y hy
    rw [eq]
    exact List.min_le_of_mem (List.mem_map.mpr ⟨y,hy,rfl⟩)
  refine ⟨x,of_decide_eq_true (List.mem_filter.mp hx).2,?_,?_⟩
  · by_cases h : load x≤B
    · exact h
    · have a : L.length*(B+1)≤(L.map load).sum := by
        have lo (y : Fin v) (hy : y∈L) : B+1≤load y := Nat.le_trans (by omega) (least y hy)
        exact min_count_sum L load (B+1) lo
      have all : (L.map load).sum≤((List.finRange v).map load).sum := by
        have p := List.filter_append_perm good (List.finRange v)
        have total := nat_sum_map_perm _ _ load p
        rw [List.map_append,List.sum_append] at total
        change (L.map load).sum+_=_ at total
        omega
      have w := Nat.mul_le_mul_right (B+1) gL
      omega
  · intro y hy
    exact least y (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hy⟩)

theorem insert_actual_hub (H : List (HubPlacement v g)) (i : Fin g) (w n : Nat)
    (forbid : List (Fin v)) (n0 : 0<n) (wN : w≤n)
    (load : ∀ x,hostPinLoad H x≤2*n-1)
    (room : (H.map HubPlacement.pins).sum < (v-forbid.length)*n) :
    ∃ h : HubPlacement v g, h.guest=i ∧ h.pins=w ∧ h.site∉forbid ∧
      (∀ y,y∉forbid→hostPinLoad H h.site≤hostPinLoad H y) ∧
      ∀ x,hostPinLoad (h::H) x≤2*n-1 := by
  have e : n-1+1=n := by omega
  have d : ((List.finRange v).map (hostPinLoad H)).sum<(v-forbid.length)*((n-1)+1) := by
    rwa [host_load_total,e]
  obtain ⟨x,xGood,xLoad,least⟩ := choose_hub_minimum (hostPinLoad H) forbid (n-1) d
  let h : HubPlacement v g := ⟨i,x,w⟩
  refine ⟨h,rfl,rfl,xGood,least,?_⟩
  intro y
  rw [host_load_push]
  by_cases eq : x=y
  · simpa only [h,eq,ite_true] using (show hostPinLoad H y+w≤2*n-1 from by rw [←eq]; omega)
  · simp only [h,eq,ite_false,Nat.add_zero]
    exact load y

end BHPT.AtomPrep.PinMerge
