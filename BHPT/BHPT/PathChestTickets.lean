module
public import BHPT.PathChestStreets

@[expose] public section

/-! A balanced ambient inventory of tickets. All ordered pairs
are included (even equal endpoints); incompatible pairs are not
activated, but will help park all unused wires. -/

namespace BHPT.PathCase.Engine
variable {α β γ : Type}

def grid (L : List α) (M : List β) := L.flatMap fun x => M.map (x,·)

theorem grid_size (L : List α) (M : List β) :
    (grid L M).length = L.length*M.length :=
  ShortWords.flat_length L (fun x => M.map (x,·)) M.length (fun _ _ => List.length_map _)

theorem grid_mem {L : List α} {M : List β} {p} :
    p ∈ grid L M ↔ p.1 ∈ L ∧ p.2 ∈ M := by
  cases p
  simp [grid]

theorem grid_simple {L : List α} {M : List β} (u : L.Nodup) (v : M.Nodup) :
    (grid L M).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a L ih =>
    have h := List.nodup_cons.mp u
    change (M.map (a,·) ++ grid L M).Nodup
    refine List.nodup_append.mpr ⟨nodup_key v ?_,ih h.2,?_⟩
    · intro a _ b _ eq; exact congrArg Prod.snd eq
    · intro e he f hf eq
      subst f
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp he
      exact h.1 (grid_mem.mp hf).1

theorem grid_balanced (L : List α) (h : L.Nodup) :
    Balanced (grid L L) := by
  have u := grid_simple h h
  have nd : ((grid L L).map Prod.swap).Nodup := nodup_key u (by
    intro a _ b _ e
    exact Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))
  have s : ((grid L L).map Prod.swap).Perm (grid L L) := by
    apply (List.perm_ext_iff_of_nodup nd u).mpr
    rintro ⟨x,y⟩
    constructor
    · intro m
      obtain ⟨⟨x,y⟩,hm,e⟩ := List.mem_map.mp m
      rw [← e,grid_mem]
      exact And.symm (grid_mem.mp hm)
    · intro m; exact List.mem_map.mpr ⟨(y,x),grid_mem.mpr (And.symm (grid_mem.mp m)),rfl⟩
  have p := s.map Prod.snd
  rw [List.map_map] at p
  exact p

theorem align [DecidableEq β] {S : List α} {T : List β} (f : α → γ) (g : β → γ)
    (p : (S.map f).Perm (T.map g)) :
    ∃ L : List (α × β), (L.map Prod.fst).Perm S ∧ (L.map Prod.snd).Perm T ∧
      ∀ e ∈ L, f e.1 = g e.2 := by
  induction S generalizing T with
  | nil =>
    have h : 0 = T.length := by simpa using p.length_eq
    rw [List.length_eq_zero_iff.mp h.symm]
    exact ⟨[],.refl _,.refl _,by simp⟩
  | cons a S ih =>
    have e := p.mem_iff.mp (show f a ∈ (a::S).map f from List.mem_map.mpr ⟨a,List.mem_cons_self ..,rfl⟩)
    obtain ⟨b,hb,t⟩ := List.mem_map.mp e
    have r := List.perm_cons_erase hb
    have u := p.trans (r.map g)
    rw [List.map_cons,List.map_cons,t] at u
    obtain ⟨L,l,r',links⟩ := ih ((List.perm_cons _).mp u)
    refine ⟨(a,b)::L,List.Perm.cons a l,(List.Perm.cons b r').trans r.symm,?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with eq|h
    · rw [eq]; exact t.symm
    · exact links _ h

theorem flat_on {f g : α → List β} {L : List α} (h : ∀ x ∈ L, f x = g x) :
    L.flatMap f = L.flatMap g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons,List.flatMap_cons,h a (List.mem_cons_self ..),
      ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))]

theorem flat_pair (L : List α) (f g : α → List β) :
    (L.flatMap (fun x => f x ++ g x)).Perm (L.flatMap f ++ L.flatMap g) := by
  induction L with
  | nil => exact .refl _
  | cons a L ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.flatMap_cons]
    exact (ih.append_left _).trans (interchange _ _ _ _)

end BHPT.PathCase.Engine
