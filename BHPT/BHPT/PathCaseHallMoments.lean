module
public import BHPT.PathCaseHall
public import BHPT.WitnessConcentration
public import BHPT.StockConcentration

@[expose] public section

/-! Exact first/second-moment evaluation for the actual bipartite
incidence relation used by both B and C. The second moment is expanded
over original ordered leaf/request IDs, so same-guest and same-parent
exceptions are charged rather than silently called independent. -/

namespace BHPT.PathCase.ParityHall
open BHPT.SmallCore BHPT.Coins BHPT.Nibble

variable {α β : Type}

def incidence (r : α → β → Prop) [DecidableRel r] (a : α) (b : β) : Rat :=
  indicator (decide (r a b))

def load (r : α → β → Prop) [DecidableRel r] (W : List β) (a : α) : Rat :=
  (W.map (incidence r a)).sum

def single (r : α → β → Prop) [DecidableRel r] (Y : List α) (b : β) : Rat :=
  (Y.map (fun a => incidence r a b)).sum

def pair (r : α → β → Prop) [DecidableRel r] (Y : List α) (b c : β) : Rat :=
  (Y.map (fun a => incidence r a b * incidence r a c)).sum

theorem load_first (r : α → β → Prop) [DecidableRel r] (Y : List α) (W : List β) :
    (Y.map (load r W)).sum = (W.map (single r Y)).sum := by
  unfold load single
  exact rat_sum_map_swap Y W (incidence r)

theorem load_second (r : α → β → Prop) [DecidableRel r] (Y : List α) (W : List β) :
    (Y.map (fun a => load r W a * load r W a)).sum =
       (W.map fun b => (W.map (pair r Y b)).sum).sum := by
  have product (a : α) :
      load r W a * load r W a =
        (W.map fun b => (W.map fun c => incidence r a b * incidence r a c).sum).sum := by
    simp only [rat_sum_map_scale]
    have e := rat_sum_map_scale W (incidence r a) (load r W a)
    calc
      _ = (W.map fun b => load r W a * incidence r a b).sum := e.symm
      _ = _ := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro b _
        rw [Rat.mul_comm]
        rfl
  rw [List.map_congr_left (fun a _ => product a)]
  rw [rat_sum_map_swap Y W]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  exact rat_sum_map_swap Y W (fun a c => incidence r a b * incidence r a c)

private theorem outside_load (r : α → β → Prop) [DecidableRel r] (Y : List α) (W : List β)
    {a : α} (aY : a∈Y) (away : a∉Hall.neighbors (fun b a => r a b) W Y) : load r W a = 0 := by
  have h : ∀ b∈W, incidence r a b=0 := by
    intro b bW
    have n : ¬r a b := fun q => away ((Hall.mem_neighbors _).mpr ⟨aY,b,bW,q⟩)
    simp [incidence,indicator,n]
  unfold load
  rw [List.map_congr_left (fun b bW => h b bW),rat_sum_const,Rat.mul_zero]

private theorem support_sum (r : α → β → Prop) [DecidableRel r] (Y : List α) (W : List β)
    (nd : Y.Nodup) (f : Rat → Rat) (f0 : f 0 = 0) :
    let V := Hall.neighbors (fun b a => r a b) W Y
    (V.map fun a => f (load r W a)).sum = (Y.map fun a => f (load r W a)).sum := by
  classical
  let V := Hall.neighbors (fun b a => r a b) W Y
  have sub : V ⊆ Y := fun a h => (Hall.mem_neighbors _ |>.mp h).1
  have ndV : V.Nodup := Hall.neighbors_nodup _ _ nd
  have perm := Hall.perm_without nd ndV sub
  have e := rat_sum_perm perm (fun a => f (load r W a))
  rw [List.map_append,List.sum_append] at e
  have z : ((Hall.without Y V).map fun a => f (load r W a)).sum = 0 := by
    rw [List.map_congr_left (g := fun _ => 0)]
    · exact (rat_sum_const _ 0).trans (Rat.mul_zero _)
    · intro a aV
      have h := Hall.mem_without.mp aV
      rw [outside_load r Y W h.1 h.2,f0]
  rw [z,Rat.add_zero] at e
  exact e

/-- Numerical first/second moment bounds on ordered original IDs
imply the required Hall expansion of the genuine support. -/
theorem support_from_row_counts (r : α → β → Prop) [DecidableRel r]
    (Y : List α) (W : List β) (nd : Y.Nodup)
    (lower upper : Rat) (lower0 : 0≤lower) (upper0 : 0≤upper)
    (first : lower ≤ (W.map (single r Y)).sum)
    (second : (W.map fun b => (W.map (pair r Y b)).sum).sum ≤ upper)
    (threshold : Nat) (strict : (threshold:Rat)*upper < lower*lower) :
    threshold < (Hall.neighbors (fun b a => r a b) W Y).length := by
  apply support_of_moments (load r W) lower upper lower0 upper0 threshold _ _ strict
  · have e := support_sum r Y W nd id rfl
    change ((Hall.neighbors (fun b a => r a b) W Y).map (load r W)).sum = (Y.map (load r W)).sum at e
    rw [e,load_first]
    exact first
  · rw [support_sum r Y W nd (fun s => s*s) (Rat.mul_zero _),load_second]
    exact second

end BHPT.PathCase.ParityHall
