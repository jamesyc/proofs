module
public import BHPT.SmallCorePartnerCharge

@[expose] public section

namespace BHPT.SmallCore.Assisted

/-- Each remaining test is a single head or both members of a future
guard pair. Paired heads must use *different* original centers. -/
inductive Test (α : Type) where
  | single : α→Test α
  | pair : α→α→Test α

def Test.heads : Test α→List α
  | .single a => [a]
  | .pair a b => [a,b]

def mask [DecidableEq α] (stock used : List α) : List α :=
  stock.filter (fun t => !decide (t∈used))

theorem mem_mask [DecidableEq α] {stock used : List α} {t : α} :
    t∈mask stock used↔t∈stock ∧ t∉used := by simp [mask]

theorem mask_length [DecidableEq α] (stock used : List α) (nd : stock.Nodup) :
    stock.length≤(mask stock used).length+used.length := by
  have cut (L : List α) : L.length=(mask L used).length+
      (L.filter (fun t => decide (t∈used))).length := by
    induction L with
    | nil => rfl
    | cons t L ih =>
      by_cases h : t∈used <;> simp [mask,h] at * <;> omega
  let A := stock.filter (fun t => decide (t∈used))
  have q : A.length≤used.length := (show A.Nodup from nd.filter _).length_le_of_subset
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  have part := cut stock
  change stock.length=(mask stock used).length+A.length at part
  omega

theorem remaining_ticket [DecidableEq α] (stock used : List α) (nd : stock.Nodup)
    (has : used.length<stock.length) : ∃ t∈stock,t∉used := by
  have p := mask_length stock used nd
  cases eq : mask stock used with
  | nil =>
    rw [eq,List.length_nil] at p
    omega
  | cons t l =>
    have h := mem_mask.mp (eq ▸ List.mem_cons_self)
    exact ⟨t,h.1,h.2⟩

noncomputable def common [DecidableEq α] (stock : List α) (ok : α→β→Prop) (s : Test β) : List α := by
  classical
  exact stock.filter (fun t => decide (∀ y∈s.heads,ok t y))

theorem mem_common [DecidableEq α] {stock : List α} {ok : α→β→Prop} {s : Test β} {t : α} :
    t∈common stock ok s↔t∈stock ∧ ∀ y∈s.heads,ok t y := by
  classical simp [common]

/-- One deterministic payment step for the good stock. The stock is
a list of *original* leaf identifiers and the center map is explicit.
The global limit counts actual spent tickets, not number of tests. -/
theorem choose_test [DecidableEq α] [DecidableEq γ]
    (stock used : List α) (center : α→γ) (ok : α→β→Prop) (s : Test β)
    (qn : Nat) (nd : stock.Nodup) (usedBound : used.length+s.heads.length≤qn)
    (rich : 3*qn≤(common stock ok s).length)
    (cap : ∀ c, (stock.filter (fun t => decide (center t=c))).length ≤ qn/1000) :
    ∃ add : List (α×β),add.map Prod.snd=s.heads ∧
      (((add.map Prod.fst)++used).Nodup ↔ used.Nodup) ∧
      (∀ c∈add,c.1∈stock ∧ ok c.1 c.2) ∧
      match s with
      | .single _ => True
      | .pair _ _ => ∀ u∈add,∀ v∈add,u≠v→center u.1≠center v.1 := by
  classical
  have both (t : α) (h : t∈common stock ok s) := mem_common.mp h
  have Cnd : (common stock ok s).Nodup := nd.filter _
  have less : used.length<(common stock ok s).length := by
    have positive : 0<s.heads.length := by cases s <;> simp [Test.heads]
    omega
  obtain ⟨a,am,no⟩ := remaining_ticket (common stock ok s) used Cnd less
  cases s with
  | single y =>
    have data := both a am
    refine ⟨[(a,y)],rfl,?_ ,?_,trivial⟩
    · simp [no]
    · intro p hp
      have eq := List.mem_singleton.mp hp
      subst p
      exact ⟨data.1,data.2 y (by simp [Test.heads])⟩
  | pair y z =>
    let B := stock.filter (fun t => decide (center t=center a))
    have bad := cap (center a)
    have bound : (used++B).length < (common stock ok (.pair y z)).length := by
      change B.length≤qn/1000 at bad
      simp only [List.length_append,Test.heads,List.length_cons,List.length_nil] at *
      omega
    obtain ⟨b,bm,bfree⟩ := remaining_ticket (common stock ok (.pair y z)) (used++B) Cnd bound
    have leave : b∉used := fun h => bfree (List.mem_append_left _ h)
    have diff : center b≠center a := fun e => bfree
      (List.mem_append_right _ (List.mem_filter.mpr ⟨(both b bm).1,decide_eq_true e⟩))
    have ab : a≠b := fun e => diff (congrArg center e.symm)
    refine ⟨[(a,y),(b,z)],rfl,?_,?_,?_⟩
    · simp [no,leave,ab]
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with eq|eq <;> subst p
      · exact ⟨(both a am).1,(both a am).2 y (by simp [Test.heads])⟩
      · exact ⟨(both b bm).1,(both b bm).2 z (by simp [Test.heads])⟩
    · intro p hp v hv ne
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp hv
      rcases hp with p|p <;> rcases hv with v|v
      · exact False.elim (ne (p.trans v.symm))
      · simpa [p,v] using diff.symm
      · simpa [p,v] using diff
      · exact False.elim (ne (p.trans v.symm))

end BHPT.SmallCore.Assisted
