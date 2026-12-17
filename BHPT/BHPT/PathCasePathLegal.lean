module
public import BHPT.PathCasePathFactor
public import BHPT.SmallCorePartial

@[expose] public section

/-! Complete path enumeration does not invent or drop placements.
Each raw trail is the same partial embedding seen in role order.
The converse includes every admissible complete real embedding. -/

namespace BHPT.PathCase.PathEnumeration
open BHPT.SmallCore

variable {u v : Nat} (F : Graph u) (G : Graph v) (W : Fin u→List (Fin v))

structure Good (P : List (Fin u×Fin v)) : Prop where
  uniqueSource : (P.map Prod.fst).Nodup
  uniqueHost : (P.map Prod.snd).Nodup
  eligible : ∀ r∈P,r.2∈W r.1
  preserve : ∀ x∈P,∀ y∈P,F.Adj x.1 y.1→G.Adj x.2 y.2

theorem Good.grow {P : List (Fin u×Fin v)} (H : Good F G W P)
    (a : Fin u) (ha : a∉P.map Prod.fst) (x : Fin v) (hx : x∈legalChoices F G W a P) :
    Good F G W ((a,x)::P) := by
  obtain ⟨xw,xf,xadj⟩ := (legalChoices_mem F G W a P x).mp hx
  refine ⟨List.nodup_cons.mpr ⟨ha,H.uniqueSource⟩,List.nodup_cons.mpr ⟨xf,H.uniqueHost⟩,?_,?_⟩
  · intro s hs
    rcases List.mem_cons.mp hs with rfl|hs
    · exact xw
    · exact H.eligible _ hs
  · intro p hp q hq e
    rcases List.mem_cons.mp hp with rfl|hp <;> rcases List.mem_cons.mp hq with rfl|hq
    · exact False.elim (F.adj_irrefl a e)
    · exact xadj _ hq e
    · exact G.adj_symm (xadj _ hp (F.adj_symm e))
    · exact H.preserve _ hp _ hq e

theorem realization_sound (A : List (Fin u)) (P R : List (Fin u×Fin v))
    (H : Good F G W P) (nd : (A++P.map Prod.fst).Nodup)
    (h : R∈routes (legalChoices F G W) A P) : Good F G W R := by
  induction A generalizing P with
  | nil =>
    have e : R=P := List.mem_singleton.mp h
    exact e.symm ▸ H
  | cons a A ih =>
    obtain ⟨x,hx,hh⟩ := List.mem_flatMap.mp h
    have n := List.nodup_cons.mp nd
    have rest : (A++(((a,x)::P).map Prod.fst)).Nodup := by
      change (A++a::P.map Prod.fst).Nodup
      exact (List.perm_middle (a:=a) (l₁:=A) (l₂:=P.map Prod.fst)).nodup_iff.mpr nd
    exact ih _ (H.grow F G W a (fun h => n.1 (List.mem_append_right _ h)) x hx) rest hh

theorem realization_complete (E : Edge.Embedding u v) (A : List (Fin u))
    (P : List (Fin u×Fin v))
    (H : ∀ x∈A,E.toFun x∈W x)
    (adj : ∀ x y,F.Adj x y→G.Adj (E.toFun x) (E.toFun y))
    (keep : ∀ t∈P,E.toFun t.1=t.2)
    (nd : (A++P.map Prod.fst).Nodup) :
    (A.reverse.map (fun a => (a,E.toFun a))++P)∈routes (legalChoices F G W) A P := by
  induction A generalizing P with
  | nil => simp [routes]
  | cons a A ih =>
    apply List.mem_flatMap.mpr
    have n := List.nodup_cons.mp nd
    refine ⟨E.toFun a,?_,?_⟩
    · apply (legalChoices_mem F G W a P (E.toFun a)).mpr
      refine ⟨H a (by simp),?_,?_⟩
      · intro bad
        obtain ⟨t,ht,et⟩ := List.mem_map.mp bad
        have e : t.1=a := E.injective ((keep t ht).trans et)
        exact n.1 (List.mem_append_right _ (List.mem_map.mpr ⟨t,ht,e⟩))
      · intro t ht e
        rw [←keep t ht]
        exact adj _ _ e
    · have hh : (A++(((a,E.toFun a)::P).map Prod.fst)).Nodup :=
        (List.perm_middle (a:=a) (l₁:=A) (l₂:=P.map Prod.fst)).nodup_iff.mpr nd
      have ee : ∀ t∈((a,E.toFun a)::P),E.toFun t.1=t.2 := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl|h
        · rfl
        · exact keep _ h
      simpa only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
        List.singleton_append] using ih ((a,E.toFun a)::P)
          (fun x hx => H x (List.mem_cons_of_mem _ hx)) ee hh

theorem Good.single {P : List (Fin u×Fin v)} (H : Good F G W P)
    {a b : Fin u×Fin v} (ha : a∈P) (hb : b∈P) (h : a.1=b.1) : a=b := by
  induction P with
  | nil => cases ha
  | cons p P ih =>
    have d := List.nodup_cons.mp H.uniqueSource
    rcases List.mem_cons.mp ha with e|ha <;> rcases List.mem_cons.mp hb with f|hb
    · exact e.trans f.symm
    · have ee : b.1=p.1 := h.symm.trans (congrArg Prod.fst e)
      exact False.elim (d.1 (List.mem_map.mpr ⟨b,hb,ee⟩))
    · have ee : a.1=p.1 := h.trans (congrArg Prod.fst f)
      exact False.elim (d.1 (List.mem_map.mpr ⟨a,ha,ee⟩))
    · have rest : Good F G W P := ⟨d.2,(List.nodup_cons.mp H.uniqueHost).2,
        fun y hy => H.eligible y (List.mem_cons_of_mem _ hy),
        fun x hx y hy => H.preserve x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
      exact ih rest ha hb

theorem Good.singleHost {P : List (Fin u×Fin v)} (H : Good F G W P)
    {a b : Fin u×Fin v} (ha : a∈P) (hb : b∈P) (h : a.2=b.2) : a=b := by
  induction P with
  | nil => cases ha
  | cons p P ih =>
    have d := List.nodup_cons.mp H.uniqueHost
    rcases List.mem_cons.mp ha with e|ha <;> rcases List.mem_cons.mp hb with f|hb
    · exact e.trans f.symm
    · have ee : b.2=p.2 := h.symm.trans (congrArg Prod.snd e)
      exact False.elim (d.1 (List.mem_map.mpr ⟨b,hb,ee⟩))
    · have ee : a.2=p.2 := h.trans (congrArg Prod.snd f)
      exact False.elim (d.1 (List.mem_map.mpr ⟨a,ha,ee⟩))
    · have rest : Good F G W P := ⟨(List.nodup_cons.mp H.uniqueSource).2,d.2,
        fun y hy => H.eligible y (List.mem_cons_of_mem _ hy),
        fun x hx y hy => H.preserve x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
      exact ih rest ha hb

theorem Good.find {P : List (Fin u×Fin v)} (cover : ∀ a:Fin u,a∈P.map Prod.fst) (a : Fin u) :
    ∃ x : Fin v,(a,x)∈P := by
  obtain ⟨b,bm,e⟩ := List.mem_map.mp (cover a)
  exact ⟨b.2,by simpa only [←e,Prod.eta] using bm⟩

/-- The exact map of a complete trail. All reported positions are
genuine, and each embedding is determined by its true roles. -/
noncomputable def Good.embedding {P : List (Fin u×Fin v)} (H : Good F G W P)
    (cover : ∀ a:Fin u,a∈P.map Prod.fst) : Edge.Embedding u v where
  toFun a := Classical.choose (Good.find cover a)
  injective := by
    intro x y e
    have a := Classical.choose_spec (Good.find cover x)
    have b := Classical.choose_spec (Good.find cover y)
    exact congrArg Prod.fst (H.singleHost F G W a b e)

theorem Good.embedding_at {P : List (Fin u×Fin v)} (H : Good F G W P)
    (cover : ∀ a:Fin u,a∈P.map Prod.fst) {z : Fin u×Fin v} (hz : z∈P) :
    (H.embedding F G W cover).toFun z.1=z.2 := by
  have a := Classical.choose_spec (Good.find cover z.1)
  exact congrArg Prod.snd (H.single F G W a hz rfl)

theorem Good.embedding_valid {P : List (Fin u×Fin v)} (H : Good F G W P)
    (cover : ∀ a:Fin u,a∈P.map Prod.fst) :
    (∀ a,(H.embedding F G W cover).toFun a∈W a) ∧
    (∀ a b,F.Adj a b→G.Adj ((H.embedding F G W cover).toFun a) ((H.embedding F G W cover).toFun b)) := by
  exact ⟨fun a => H.eligible _ (Classical.choose_spec (Good.find cover a)),
    fun a b e => H.preserve _ (Classical.choose_spec (Good.find cover a))
      _ (Classical.choose_spec (Good.find cover b)) e⟩

end BHPT.PathCase.PathEnumeration
