module
public import BHPT.PathCaseOddGuestDraw
public import BHPT.PathCaseCNamers

@[expose] public section

/-! Actual distinguished-host owners, recovered from the untouched
source paths. A paired endpoint is never created by a list
multiplicity: its genuine exterior image identifies its unique crop. -/
namespace BHPT.PathCase.OddActual
open BHPT.Coins BHPT.Nibble BHPT.SmallCore BHPT.AtomPrep BHPT.TerminalMoments

variable {b m : Nat} {Fam : Family m} {BP : (i : Fin m)→BarePacking (Fam i)}
  {C : Plans BP} (A : Exterior C b)

abbrev Tip (i : Fin m) := Fin (C i).count×Bool

def localTip (i : Fin m) (a : Tip (C:=C) i) : Fin (((C i).kind a.1).length+1) :=
  if a.2 then Fin.last ((C i).kind a.1).length else 0

def image (i : Fin m) (a : Tip (C:=C) i) : Fin (hostOrder b) :=
  A.image i (((C i).request a.1).site (localTip i a))

theorem installed (i : Fin m) (a : Tip (C:=C) i) :
    ¬ (C i).cutInterior (((C i).request a.1).site (localTip i a)) := by
  rcases a with ⟨j,c⟩
  cases c
  · exact ((C i).keeps_endpoints j).1
  · exact ((C i).keeps_endpoints j).2

theorem image_inj (i : Fin m) {a c : Tip (C:=C) i} (e : image A i a=image A i c) : a=c := by
  have e1 := A.injective i _ _ (installed i a) (installed i c) e
  have own : a.1=c.1 := Classical.byContradiction (fun h =>
    (C i).request_disjoint h (localTip i a) (localTip i c) e1)
  rcases a with ⟨a,t⟩
  rcases c with ⟨c,s⟩
  change a=c at own
  subst c
  have pos := (C i).request a |>.inj e1
  have length := ((C i).kind a).length_ge_two
  cases t <;> cases s <;> try rfl
  all_goals
    have e := congrArg Fin.val pos
    simp [localTip] at e
    omega

def tipList (i : Fin m) : List (Tip (C:=C) i) :=
  (List.finRange (C i).count).flatMap (fun a => [(a,false),(a,true)])

theorem tipList_nd (i : Fin m) : (tipList (C:=C) i).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun a _ => by simp, (List.nodup_finRange _).imp ?_⟩
  intro a c h x hx y hy p
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> exact h (congrArg Prod.fst p)

@[simp] theorem tip_mem (i : Fin m) (a : Tip (C:=C) i) : a∈tipList i := by
  exact List.mem_flatMap.mpr ⟨a.1,List.mem_finRange _,
    by obtain ⟨j,b⟩ := a; cases b <;> simp⟩

def active (i : Fin m) (o : Fin (hostOrder b)) : List (Tip (C:=C) i) :=
  (tipList i).filter fun a => image A i a==o

theorem active_small (i : Fin m) (o : Fin (hostOrder b)) : (active A i o).length≤1 := by
  apply singleton_count_by_unique _ (tipList_nd (C:=C) i)
  intro x y hx hy a b
  exact image_inj A i ((beq_iff_eq.mp a).trans (beq_iff_eq.mp b).symm)

def anchored (o : Fin (hostOrder b)) : List (Fin m) :=
  (List.finRange m).filter fun i => decide (0<(active A i o).length)

theorem anchored_mem (o : Fin (hostOrder b)) (i : Fin m) :
    i∈anchored A o ↔ ∃ a : Tip (C:=C) i,image A i a=o := by
  simp only [anchored,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  unfold active
  rw [List.length_pos_iff_exists_mem]
  simp only [List.mem_filter,tip_mem,true_and,beq_iff_eq]

noncomputable def uniqueTip (o : Fin (hostOrder b)) (i : Fin m) (h : i∈anchored A o) : Tip (C:=C) i :=
  Classical.choose ((anchored_mem A o i).mp h)

theorem unique_tip_here (o : Fin (hostOrder b)) (i : Fin m) (h : i∈anchored A o) :
    image A i (uniqueTip A o i h)=o := Classical.choose_spec ((anchored_mem A o i).mp h)

theorem unique_tip_same (o : Fin (hostOrder b)) (i : Fin m) (h : i∈anchored A o)
    (a : Tip (C:=C) i) (here : image A i a=o) : a=uniqueTip A o i h :=
  image_inj A i (here.trans (unique_tip_here A o i h).symm)

theorem free_is_not_anchor (free : Fin m→Fin (hostOrder b)→Bool)
    (closed : ∀ i x,¬(C i).cutInterior x→free i (A.image i x)=false)
    (i : Fin m) (o : Fin (hostOrder b)) (f : free i o=true) : i∉anchored A o := by
  intro h
  obtain ⟨a,e⟩ := (anchored_mem A o i).mp h
  have bad := closed i _ (installed i a)
  change free i (image A i a)=false at bad
  rw [e,f] at bad
  cases bad

def rows (free : Fin m→Fin (hostOrder b)→Bool)
    (closed : ∀ i x,¬(C i).cutInterior x→free i (A.image i x)=false)
    (o : Fin (hostOrder b)) (T : List (Fin m)) (nd : T.Nodup) (f : ∀ i∈T,free i o=true) : OddRow m :=
  ⟨anchored A o,T,(List.nodup_finRange _).filter _,nd,
    fun i h k => free_is_not_anchor A free closed i o (f i k) h⟩

def ends (i : Fin m) (a : Fin (C i).count) : Fin (hostOrder b)×Fin (hostOrder b) :=
  (image A i (a,false),image A i (a,true))

def allEnds : List (Fin (hostOrder b)×Fin (hostOrder b)) :=
  (List.finRange m).flatMap fun i => (List.finRange (C i).count).map (ends A i)

private theorem nat_flat_sum {α β : Type} (L : List α) (f : α→List β) (u : β→Nat) :
    ((L.flatMap f).map u).sum=(L.map fun a => ((f a).map u).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem owned_count (o : Fin (hostOrder b)) :
    (anchored A o).length=endIncidence o (allEnds A) := by
  let f (i : Fin m) := ((active A i o).length)
  have h (i : Fin m) :
      (((List.finRange (C i).count).map (ends A i)).map (fun a => point o a.1+point o a.2)).sum=f i := by
    unfold f active tipList
    rw [←List.countP_eq_length_filter,List.countP_flatMap,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    change point o (image A i (a,false))+point o (image A i (a,true)) =
      ([(a,false),(a,true)] : List (Tip (C:=C) i)).countP (fun z => image A i z==o)
    rw [List.countP_cons,List.countP_cons,List.countP_nil]
    by_cases h₀ : image A i (a,false)=o <;> by_cases h₁ : image A i (a,true)=o
    all_goals
      have h₀' : (o=image A i (a,false)) ↔ image A i (a,false)=o := Eq.comm
      have h₁' : (o=image A i (a,true)) ↔ image A i (a,true)=o := Eq.comm
      simp [point,h₀',h₁',h₀,h₁]
  unfold endIncidence allEnds
  rw [nat_flat_sum,List.map_congr_left (fun a _ => h a)]
  have e (i : Fin m) : (if 0<f i then 1 else 0)=f i := by
    have b := active_small A i o
    change f i≤1 at b
    split <;> omega
  change ((List.finRange m).filter (fun i => decide (0<(active A i o).length))).length=_
  rw [←DegreeLedger.count_eq_length_filter]
  unfold DegreeLedger.count
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simpa only [decide_eq_true_eq] using e i

theorem actual_quota (o : Fin (hostOrder b)) (G : Graph (hostOrder b))
    (parity : LedgerParity G (allEnds A)) (room : (anchored A o).length≤G.degree o) :
    (anchored A o).length+2*((G.degree o-(anchored A o).length)/2)=G.degree o := by
  have h := parity o
  change G.degree o%2=endIncidence o (allEnds A)%2 at h
  rw [←owned_count] at h
  omega

end BHPT.PathCase.OddActual
