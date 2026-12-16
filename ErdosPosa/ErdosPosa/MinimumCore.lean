module
public import ErdosPosa.Exchange

@[expose] public section
namespace ErdosPosa

theorem exists_shortest {V : Type} {F : List V → Prop}
    (feasible : ∃ Z, F Z) :
    ∃ B, F B ∧ ∀ Z, F Z → B.length ≤ Z.length := by
  classical
  obtain ⟨Z,hZ⟩ := feasible
  have aux (n : Nat) : (∃ W : List V, F W ∧ W.length ≤ n) →
      ∃ B, F B ∧ ∀ W, F W → B.length ≤ W.length := by
    induction n with
    | zero =>
      rintro ⟨W,hW,hN⟩
      exact ⟨W,hW,fun T _ => by omega⟩
    | succ n ih =>
      intro h
      by_cases he : ∃ W : List V, F W ∧ W.length ≤ n
      · exact ih he
      · obtain ⟨W,hW,hN⟩ := h
        refine ⟨W,hW,?_⟩
        intro T hT
        suffices n < T.length by omega
        exact Nat.lt_of_not_ge (fun h' => he ⟨T,hT,h'⟩)
  exact aux Z.length ⟨Z,hZ,Nat.le_refl _⟩

theorem exists_minimum_core {V P : Type} {H : Graph P} {G : Graph V} {R : Region V}
    {d : Nat} (enum : List V) (hall : ∀ ⦃v⦄, R v → v ∈ enum) :
    ∃ B, ValidCore H G R d B ∧ ∀ Z, ValidCore H G R d Z → B.length ≤ Z.length := by
  apply exists_shortest
  refine ⟨enum, ?_⟩
  exact fun _ hv hn => False.elim (hn (hall hv))

theorem empty_core_excludes {V P : Type} {H : Graph P} {G : Graph V} {R : Region V}
    {d : Nat} (hc : Connected H) (i : P) (h : ValidCore H G R d []) :
    ¬HasModel H G R := by
  rintro ⟨M,hM⟩
  obtain ⟨x,hx⟩ := M.inhabit i
  have hx' : minusList R [] x := ⟨hM ⟨i,hx⟩, by simp⟩
  apply (h x hx'.1 hx'.2).1
  exact ⟨M, M.propagate hc (fun hu hv he => hu.step he ⟨hM hv, by simp⟩)
    ⟨i,hx⟩ (.refl hx')⟩

/-- Interface between the minimum-core logic and the remaining density and
selection arguments. The first alternative is an explicit small model already
lifted to H with a bounded retired region; the second goes through the formal
exchange lemma, rather than assuming the minimum-core contradiction. -/
theorem retirement_from_exchange {V P : Type} {H : Graph P} {G : Graph V}
    {R : Region V} {cost d : Nat} (hc : Connected H) (i : P)
    (enum : List V) (hall : ∀ ⦃v⦄, R v → v ∈ enum) (hm : HasModel H G R)
    (certify : ∀ B, ValidCore H G R d B → B ≠ [] →
      Nonempty (Retirement H G R cost) ∨
        ∃ (S C W Z : List V) (t : Nat),
          (∀ v, v ∈ B ↔ v ∈ C ∨ v ∈ S) ∧
          C.length+S.length ≤ B.length ∧
          (∀ ⦃v⦄, v ∈ W → v ∈ B) ∧
          (∀ ⦃v⦄, CoreFootprint G R B S v → v ∈ W) ∧
          W.length ≤ cost ∧
          ((HasModel H G (ExchangeWindow G R B S W)) ∨
            ((∀ ⦃v⦄, v ∈ Z → ExchangeWindow G R B S W v) ∧
             ¬HasModel H G (ExchangeWindow G R B S W) ∧
             WindowQuota G R B S W Z t ∧ t+Z.length ≤ d ∧ Z.length < S.length))) :
    Nonempty (Retirement H G R cost) := by
  obtain ⟨B,hB,hmin⟩ := exists_minimum_core (d := d) enum hall
  have hne : B ≠ [] := by
    intro he
    subst B
    exact empty_core_excludes hc i hB hm
  rcases certify B hB hne with hr | ⟨S,C,W,Z,t,hparts,hsize,hWB,hW,hcost,hw⟩
  · exact hr
  · rcases hw with hw | ⟨hZ,hfree,hquota,hbudget,hsave⟩
    · exact retire_of_window hc ⟨i⟩ hB hWB hW hcost hw
    · exact False.elim (exchange_impossible hB hmin hparts hsize hWB hW
        hZ hfree hquota hbudget hsave)

end ErdosPosa
