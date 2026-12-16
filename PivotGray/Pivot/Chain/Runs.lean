module
public import Pivot.Chain.Pairing

/-!
# Grouping the F defects

Split the auxiliary listing before each regular row. Each group consists
of its host and a possibly empty run of consecutive defective rows. The
runs are disjoint even when hosts are separated by a single edge.
-/
@[expose] public section
namespace Pivot.Defects
variable {Y : Type} {S D : Y → Prop} {Q : Y → Y → Prop} {M : Y → List Y}

structure Groups (S D : Y → Prop) (Q : Y → Y → Prop) (M : Y → List Y) : Prop where
  host : ∀ g, M g ≠ [] → S g ∧ ¬ D g
  run : ∀ g, (M g).Nodup ∧ Steps Q (g :: M g) ∧ ∀ d ∈ M g, S d ∧ D d
  unique : ∀ g h d, d ∈ M g → d ∈ M h → g = h
  cover : ∀ d, S d → D d → ∃ g, d ∈ M g

theorem Groups.congr (p : Groups S D Q M) {T : Y → Prop} (eq : ∀ d, S d ↔ T d) :
    Groups T D Q M := by
  have : S = T := funext fun d => propext (eq d)
  exact this ▸ p

theorem Groups.empty (D : Y → Prop) (Q : Y → Y → Prop) :
    Groups (fun _ : Y => False) D Q (fun _ => []) := by
  constructor <;> simp [Steps]

theorem Groups.add (p : Groups S D Q M) {g : Y} (ng : ¬ S g) (good : ¬ D g)
    {xs : List Y} (bad : ∀ x ∈ xs, D x) (fresh : ∀ x ∈ xs, ¬ S x)
    (nd : xs.Nodup) (st : Steps Q (g :: xs)) :
    ∃ N, Groups (fun z => z = g ∨ z ∈ xs ∨ S z) D Q N := by
  classical
  let N := fun h => if h = g then xs else M h
  refine ⟨N,?_⟩
  constructor
  · intro h hn
    by_cases e : h = g
    · exact ⟨.inl e,e.symm ▸ good⟩
    · have hh := p.host h (by simpa [N,e] using hn)
      exact ⟨.inr (.inr hh.1),hh.2⟩
  · intro h
    by_cases e : h = g
    · subst h
      simp only [N,ite_true]
      exact ⟨nd,st,fun d hd => ⟨.inr (.inl hd),bad d hd⟩⟩
    · simp only [N,e,ite_false]
      obtain ⟨n,s,b⟩ := p.run h
      exact ⟨n,s,fun d hd => ⟨.inr (.inr (b d hd).1),(b d hd).2⟩⟩
  · intro h i d hd hi
    by_cases eh : h = g <;> by_cases ei : i = g <;> simp only [N,eh,ei,ite_true,ite_false] at hd hi
    · exact eh.trans ei.symm
    · exact (fresh d hd ((p.run i).2.2 d hi).1).elim
    · exact (fresh d hi ((p.run h).2.2 d hd).1).elim
    · exact p.unique h i d hd hi
  · rintro d (e | m | s) hd
    · exact (good (e ▸ hd)).elim
    · exact ⟨g,by simpa [N] using m⟩
    · obtain ⟨h,hh⟩ := p.cover d s hd
      have ne : h ≠ g := by
        intro he
        subst h
        exact ng (p.host g (fun e => by simp [e] at hh)).1
      exact ⟨h,by simpa [N,ne] using hh⟩

private theorem leading (D : Y → Prop) (xs : List Y) :
    ∃ ys zs, xs = ys ++ zs ∧ (∀ y ∈ ys, D y) ∧ (∀ z, zs.head? = some z → ¬ D z) := by
  induction xs with
  | nil => exact ⟨[],[],by simp⟩
  | cons x xs ih =>
    by_cases hx : D x
    · obtain ⟨ys,zs,rfl,b,c⟩ := ih
      exact ⟨x::ys,zs,rfl,by simpa using And.intro hx b,c⟩
    · exact ⟨[],x::xs,rfl,by simp,by simpa using hx⟩

private theorem separate {xs ys : List Y} (h : (xs ++ ys).Nodup) :
    xs.Nodup ∧ ys.Nodup ∧ ∀ x ∈ xs, x ∉ ys := by
  induction xs with
  | nil => simpa using h
  | cons x xs ih =>
    have e : x ∉ xs ++ ys ∧ (xs ++ ys).Nodup := List.nodup_cons.mp h
    have z := ih e.2
    simp only [List.mem_append,not_or] at e
    exact ⟨List.nodup_cons.mpr ⟨e.1.1,z.1⟩,z.2.1,by simpa using And.intro e.1.2 z.2.2⟩

private theorem steps_cut {xs ys : List Y} (h : Steps Q (xs ++ ys)) :
    Steps Q xs ∧ Steps Q ys := by
  induction xs with
  | nil => exact ⟨trivial,h⟩
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => exact ⟨trivial,trivial⟩
      | cons => exact ⟨trivial,h.2⟩
    | cons y ys =>
      have f := ih h.2
      exact ⟨⟨h.1,f.1⟩,f.2⟩

private theorem groupList (g : Y) (xs : List Y) (good : ¬ D g)
    (nd : (g::xs).Nodup) (walk : Steps Q (g::xs)) :
    ∃ M, Groups (fun z => z ∈ g::xs) D Q M := by
  obtain ⟨run,rest,eq,bad,endRun⟩ := leading D xs
  have tail : ∃ M, Groups (fun z => z ∈ rest) D Q M := by
    cases rest with
    | nil => exact ⟨_,(Groups.empty D Q).congr (by simp)⟩
    | cons h ys =>
      have q : (g :: run) ++ (h::ys) = g::xs := by simp [eq]
      exact groupList h ys (endRun h rfl) (separate (q.symm ▸ nd)).2.1
        (steps_cut (q.symm ▸ walk)).2
  obtain ⟨M,p⟩ := tail
  subst xs
  have n := List.nodup_cons.mp nd
  have ng := fun h => n.1 (List.mem_append.mpr (.inr h))
  obtain ⟨nrun,_,fresh⟩ := separate n.2
  have w : Steps Q (g::run) := (steps_cut (xs := g::run) (ys := rest) walk).1
  obtain ⟨N,l⟩ := p.add ng good bad fresh nrun w
  exact ⟨N,l.congr (by simp)⟩
termination_by xs.length
decreasing_by simp [eq]; omega

theorem group {u v : Y} (h : Hamilton S Q u v) (first : ¬ D u) :
    ∃ M, Groups S D Q M := by
  obtain ⟨xs,nd,mem,walk,hd,_⟩ := h
  cases xs with
  | nil => contradiction
  | cons g xs =>
    have he := Option.some.inj hd
    subst u
    obtain ⟨M,p⟩ := groupList g xs first nd walk
    exact ⟨M,p.congr mem⟩

end Pivot.Defects
