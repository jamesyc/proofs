module
public import BHPT.SmallCoreGreedyLower

@[expose] public section

/-! The actual terminal-segment witness used by masked greedy
compensation. The omitted terms are counted once, from the physical
prefix and suffix lists. -/
namespace BHPT.SmallCore.RegularGreedy
variable {q : Nat}

def terminalWitnesses (T : List (Move q)) (x : Fin q) : List (Fin q) :=
  (List.finRange q).filter fun y => T.any fun e => decide (e.host=y ∧ x∈e.allowed)

theorem terminalWitnesses_mem (T : List (Move q)) (x y : Fin q) :
    y∈terminalWitnesses T x ↔ ∃ e∈T,e.host=y ∧ x∈e.allowed := by
  simp [terminalWitnesses,List.any_eq_true]

theorem terminalWitnesses_nodup (T : List (Move q)) (x : Fin q) :
    (terminalWitnesses T x).Nodup := (List.nodup_finRange _).filter _

/-- Every actual witness recipient in the suffix had low initial
suffix load, since its chosen step could also reach x. -/
theorem suffix_event_low {S : Fin q→Nat} {T : List (Move q)} (law : Legal S T)
    (x : Fin q) (e : Move q) (em : e∈T) (available : x∈e.allowed) :
    S e.host≤final S T x := by
  induction law with
  | done => exact False.elim (List.not_mem_nil em)
  | step U f T placed least law ih =>
    rcases List.mem_cons.mp em with head | tail
    · subst f
      exact Nat.le_trans (least x available)
        (Nat.le_trans (update_mono U e x) (final_mono (update U e) T x))
    · exact Nat.le_trans (update_mono U f e.host) (ih tail)

theorem suffix_witness_low {S : Fin q→Nat} {T : List (Move q)} (law : Legal S T)
    (x : Fin q) (y : Fin q) (hit : y∈terminalWitnesses T x) :
    S y≤final S T x := by
  obtain ⟨e,em,here,available⟩ := (terminalWitnesses_mem T x y).mp hit
  rw [←here]
  exact suffix_event_low law x e em available

theorem terminal_mass_bound {S : Fin q→Nat} {P T : List (Move q)}
    (law : Legal S (P++T)) (initialMax M : Nat)
    (small : ∀ e∈P,e.weight≤M) (initial : ∀ x,S x≤initialMax) (x : Fin q) :
    mass (List.finRange q) S+weight (P++T)≤
      q*(max (final S (P++T) x) initialMax+M)+
        omitted P (sees (terminalWitnesses T x))+weight T := by
  obtain ⟨before,after⟩ := law.cut
  have through : ∀ y∈terminalWitnesses T x,final S P y≤final S (P++T) x := by
    intro y seen
    rw [final_append]
    exact suffix_witness_low after x y seen
  have ceil := witness_ceiling before (terminalWitnesses T x) (final S (P++T) x) through
  have h := min_total_bound _ _ initialMax M ceil small initial
  unfold weight at *
  rw [show mass (P++T) Move.weight=
    mass P Move.weight+mass T Move.weight by simp [mass]]
  omega

theorem charge_witness_bound (T : List (Move q)) (x : Fin q) (cap : Nat)
    (per : ∀ y,covered T (allowedAt x) y≤cap) :
    weight (T.filter (allowedAt x))≤cap*(terminalWitnesses T x).length := by
  let W := terminalWitnesses T x
  let G := T.filter (allowedAt x)
  have sum := DegreeLedger.sum_map_le W (covered T (allowedAt x)) (fun _ => cap) (fun y _ => per y)
  rw [DegreeLedger.sum_map_const] at sum
  change mass W (fun y => mass (bucket G Move.host y) Move.weight)≤_ at sum
  rw [mass_weighted_bucket W (terminalWitnesses_nodup T x) G Move.host Move.weight] at sum
  have supported : G.filter (fun e => decide (e.host∈W))=G := by
    apply List.filter_eq_self.mpr
    intro e mem
    have em := List.mem_filter.mp mem
    exact decide_eq_true ((terminalWitnesses_mem T x e.host).mpr
      ⟨e,em.1,rfl,(allowedAt_iff x e).mp em.2⟩)
  rw [supported] at sum
  exact sum

end BHPT.SmallCore.RegularGreedy
