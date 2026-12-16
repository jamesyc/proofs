module
public import Pivot.Chain.Colour

/-! # Optional choices on the fixed-first sheet

The pure blue ray supports just the two universal labels. After removal
of this row all optional transports therefore survive. A break at the
reflected first position is a common anchor even if the blue label there
has several copies.
-/
@[expose] public section
namespace Pivot.Two
open Line
noncomputable section
variable {g : Nat} (D : Two g)

abbrev choices := options D.G
abbrev rest (y : State (g+1)) := D.fixed y ∧ y ≠ D.x
abbrev Residue (p : State (g+2)) := D.G.Valid p ∧ D.rest (p ∘ Fin.castAdd 1)
abbrev Pair (p : State (g+2)) := D.G.Valid p ∧ p ∘ Fin.castAdd 1 = D.x

theorem both (y) (hy : D.fixed y) : D.e ∈ D.choices y ∧ D.last ∈ D.choices y := by
  have ok := (terminal_partition D.G _ y).mp (.inr hy.1)
  have valid := (terminal_right D.G D.right y).mpr ok
  rw [r,D.P.ray_last] at valid
  have eq : addLast y D.last 0 = D.P.l 0 := (addLast_low y _ (0 : Fin (g+1))).trans hy.2
  exact ⟨(mem_options D.G).mpr valid,
    (mem_options D.G).mpr (replaceLast D.G valid D.closing.1 (.step (j := 0)
      (by simp [Net.parent,D.closing.2]) (.exit (by simp [Net.parent,eq,
        (D.P.left _).2,leftHead]))))⟩

theorem x_fixed : D.fixed D.x := by
  obtain ⟨_,_,p⟩ := D.rows
  exact p.ends.1

/-- A non-root choice different from the closing choice would trap
every strictly positive position in the positive positions. -/
theorem x_only (a : Nat) (ha : a ∈ D.choices D.x) : a = D.e ∨ a = D.last := by
  have valid := (mem_options D.G).mp ha
  have mem : a ∈ D.G.labels (Fin.last (g+1)) := by
    simpa only [addLast_high] using valid.1 (Fin.last (g+1))
  cases eq : D.G.head (Fin.last (g+1)) a with
  | none =>
    rcases D.ends _ _ ⟨mem,eq⟩ with ⟨h,_⟩ | ⟨_,e⟩
    · simp at h
    · exact .inl (e.trans (D.P.ray_last _))
  | some t =>
    by_cases h : t = 0
    · exact .inr (D.unique a mem (by rw [eq,h]))
    let f := D.G.parent (addLast D.x a)
    have next : ∀ i : Fin (g+2), 0 < i.val → ∃ j : Fin (g+2), f i = some j ∧ 0 < j.val := by
      intro i hi
      by_cases lt : i.val < g+1
      · let j : Fin (g+1) := ⟨i.val,lt⟩
        refine ⟨⟨i.val+1,by omega⟩,?_,by simp⟩
        rw [show f i = D.G.head i (addLast D.x a (j.castAdd 1)) from rfl,
          addLast_low,D.x_pos _ hi,show D.v j = D.r i from rfl,(D.right i).2]
        simp [rightHead,lt]
      · have last : i = Fin.last (g+1) := Fin.ext (by simp; omega)
        subst i
        exact ⟨t,by simp [f,Net.parent,eq],Nat.pos_of_ne_zero (fun e => h (Fin.ext e))⟩
    have avoid : ∀ i, Escapes f i → ¬0 < i.val := by
      intro i p
      induction p with
      | @exit j e =>
        intro hj
        obtain ⟨k,hk,_⟩ := next j hj
        rw [e] at hk; contradiction
      | @step j k e _ ih =>
        intro hj
        obtain ⟨m,hm,pm⟩ := next j hj
        exact ih ((Option.some.inj (hm.symm.trans e)) ▸ pm)
    exact False.elim (avoid _ (valid.2 (Fin.last (g+1))) (by simp))

theorem pair_path : Hamilton D.Pair Flip (addLast D.x D.e) D.P.E := by
  rw [← D.x_end]
  have edge : Flip (addLast D.x D.e) (addLast D.x D.last) :=
    addLast_flip (.inr ⟨rfl,D.sep⟩)
  have ds : ∀ p, p = addLast D.x D.e → p = addLast D.x D.last → False :=
    by rintro _ rfl h; exact D.sep (addLast_inj h).2
  apply ((Hamilton.singleton _ _).join (Hamilton.singleton _ _) ds edge).congr
  intro p
  constructor
  · rintro (rfl | rfl)
    · exact ⟨(mem_options D.G).mp (D.both _ D.x_fixed).1,
        funext fun i => addLast_low _ _ i⟩
    · exact ⟨(mem_options D.G).mp (D.both _ D.x_fixed).2,
        funext fun i => addLast_low _ _ i⟩
  · rintro ⟨hp,eq⟩
    have ep := addLast_eta p
    rw [eq] at ep
    have a := D.x_only _ ((mem_options D.G).mpr (by rw [ep]; exact hp))
    rcases a with e | e
    · rw [e] at ep; exact .inl ep.symm
    · rw [e] at ep; exact .inr ep.symm

theorem blue_split (p) : D.Blue p ↔ D.Residue p ∨ D.Pair p := by
  constructor
  · intro hp
    exact (Classical.em (p ∘ Fin.castAdd 1 = D.x)).elim
      (fun eq => .inr ⟨hp.1,eq⟩) (fun ne => .inl ⟨hp.1,hp.2,ne⟩)
  · rintro (h | h)
    · exact ⟨h.1,h.2.1⟩
    · exact ⟨h.1,h.2.symm ▸ D.x_fixed⟩

theorem rest_pair {p} (h : D.Residue p) (k : D.Pair p) : False := h.2.2 k.2

theorem fullBlue (no : ¬ InternalExit D.T) :
    Hamilton D.Blue Flip (addLast D.x D.e) D.P.E := by
  obtain ⟨b,br,rows⟩ := D.rows
  obtain ⟨s,hs,eq⟩ := D.first_bridge br no
  have p := rows.optionalRails Flip.symm D.choices D.sep D.both (by
    intro y hy a ha _ _
    rw [← eq]
    exact boundaryReset D.G D.P.size D.P.left hs hy ha)
  rw [← D.x_end]
  exact liftRows D.G p

theorem reach {s} (hs : Right D.G s)
    (y) (hy : D.rest y) (a : Nat) (ha : a ∈ D.choices y) (ne : a ≠ D.e) (nl : a ≠ D.last) :
    ∃ W : State (g+1) → Prop, (∀ w, W w → D.rest w ∧ a ∈ D.choices w) ∧
      Hamilton W Flip y (bridgeRow (Nat.zero_lt_succ g) D.P.l s) := by
  obtain ⟨W,sub,path⟩ := boundaryReset D.G D.P.size D.P.left hs hy.1 ha
  refine ⟨W,?_,path⟩
  intro w hw
  obtain ⟨fw,aw⟩ := sub w hw
  refine ⟨⟨fw,?_⟩,aw⟩
  intro e
  subst w
  exact (D.x_only a aw).elim ne nl

theorem bridge_flip : Flip D.u D.bridge := by
  rw [← D.usual_bridge]
  let d := lastPos (g+1) (Nat.zero_lt_succ g)
  exact ⟨d,by rw [bridgeRow,Chain.set_self]; exact D.diff _,
    fun i hi => (Chain.set_other _ hi _).symm⟩

theorem residualRows {y : State (g+1)} (hy : D.rest y)
    (choice : onlyFirst D.T ∨ y ≠ D.bridge) :
    ∃ w a, Flip D.u w ∧ Hamilton D.Residue Flip (addLast y D.e) (addLast w a) := by
  obtain ⟨b,br,rows⟩ := D.rows
  have ne : D.x ≠ D.link b := by
    intro e
    rw [← e] at rows
    exact hy.2 (rows.sole y hy.1)
  obtain ⟨t,_,cut⟩ := rows.uncons ne
  have order : Hamilton D.rest Flip (D.link b) t := cut.rev Flip.symm
  have labels : ∀ z, D.rest z → D.e ∈ D.choices z ∧ D.last ∈ D.choices z :=
    fun z hz => D.both z hz.1
  rcases choice with only | avoid
  · have no : ¬ InternalExit D.T := by
      rintro ⟨i,hi,_,a,ex⟩
      exact (Nat.ne_of_gt hi) (only i a ex)
    obtain ⟨s,hs,eq⟩ := D.first_bridge br no
    obtain ⟨a,p⟩ := order.arbitraryAnchored hy Flip.symm D.sep labels
      (by rw [← eq]; exact D.reach hs)
    exact ⟨_,_,D.link_break br,liftRows D.G p⟩
  have hub : ∀ z, D.rest z → ∀ k ∈ D.choices z, k ≠ D.e → k ≠ D.last →
      ∃ W : State (g+1) → Prop, (∀ w, W w → D.rest w ∧ k ∈ D.choices w) ∧
        Hamilton W Flip z D.bridge := by
    rw [← D.usual_bridge]; exact D.reach D.right
  have conn := optionsConnected Flip.symm hub
  by_cases plural : PluralOptions D.rest D.choices D.e D.last
  · obtain ⟨a,p⟩ := order.arbitraryRails hy Flip.symm D.sep labels conn (.inl plural)
    exact ⟨_,_,D.link_break br,liftRows D.G p⟩
  have unique : ∃ z, D.rest z ∧ Active D.choices D.e D.last z ∧
      ∀ u, D.rest u → Active D.choices D.e D.last u → u = z := by
    apply Classical.byContradiction
    intro bad
    apply plural
    intro z hz hz'
    apply Classical.byContradiction
    intro bad'
    exact bad ⟨z,hz,hz',fun u hu hu' => Classical.byContradiction
      (fun ne => bad' ⟨u,hu,hu',ne⟩)⟩
  obtain ⟨z,hz,⟨a,ha,ae,al⟩,single⟩ := unique
  obtain ⟨_,sub,p⟩ := hub z hz a ha ae al
  have hx := sub D.bridge p.ends.2
  have eq := single _ hx.1 ⟨a,hx.2,ae,al⟩
  subst z
  have out := order.singleOption hy Flip.symm D.sep labels (k := D.bridge) (d := a)
    ⟨⟨hz,ha⟩,ae,al⟩ single (.inl (Ne.symm avoid))
  exact ⟨_,_,D.bridge_flip,liftRows D.G out⟩

end
end Pivot.Two
