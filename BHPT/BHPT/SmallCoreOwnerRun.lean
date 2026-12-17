module
public import BHPT.SmallCoreOwnerChoices

@[expose] public section

/-! Generate real capped owner assignments adaptively from a
constant-size finite reservoir, rather than assuming legal draws. -/
namespace BHPT.SmallCore.DiffuseOwner

def run (b : Nat) (bMin : 10000≤b) :
    (d : Nat)→(history : List (Fin (b/100)))→history.length+d=8*b→ForestRun (b/100) d
  | 0, _, _ => .finished
  | d+1, history, sum =>
    let legal := choices history
    have floor := choices_lower b bMin history (by omega)
    have pos : 0<b/200 := by omega
    .draw legal (Nat.lt_of_lt_of_le pos floor) (choices_nodup history) (fun x =>
      run b bMin d (history++[x.val]) (by simp; omega))

theorem run_enough (b : Nat) (bMin : 10000≤b) (d : Nat)
    (hist : List (Fin (b/100))) (sum : hist.length+d=8*b) :
    (run b bMin d hist sum).enough (b/200) := by
  induction d generalizing hist with
  | zero => trivial
  | succ d ih =>
    change b/200≤(choices hist).length ∧ _
    refine ⟨choices_lower b bMin hist (by omega),?_⟩
    intro x
    exact ih (hist++[x.val]) (by simp; omega)

inductive LegalTrace {a : Nat} : List (Fin a)→List (Fin a)→Prop
  | done (h) : LegalTrace h []
  | step (h) (x) (xs) : x∈choices h→LegalTrace (h++[x]) xs→LegalTrace h (x::xs)

theorem reached_legal (b : Nat) (bMin : 10000≤b) (d : Nat)
    (hist : List (Fin (b/100))) (sum : hist.length+d=8*b)
    (tr : List (Fin (b/100))) (live : (run b bMin d hist sum).Reached tr) :
    LegalTrace hist tr := by
  induction d generalizing hist tr with
  | zero =>
    change (ForestRun.finished).Reached tr at live
    cases live
    exact .done _
  | succ d ih =>
    change (ForestRun.draw (choices hist) _ _ (fun x => run b bMin d (hist++[x.val]) _)).Reached tr at live
    cases live with
    | @step _ _ _ _ _ x tail entered =>
      exact .step hist x.val tail x.property (ih (hist++[x.val]) _ tail entered)

namespace LegalTrace
variable {a : Nat} {h L : List (Fin a)}

theorem degree_bounded (trace : LegalTrace h L)
    (bound : ∀ x,degree h x≤2000) (x : Fin a) :
    degree (h++L) x≤2000 := by
  induction trace with
  | done h =>
    simpa only [List.append_nil] using bound x
  | step h y ys legal trace ih =>
    have v := ih (extend_bounded h y legal bound)
    simpa only [List.append_assoc,List.singleton_append] using v

theorem atIndex (trace : LegalTrace h L) (t : Nat) (bound : t<L.length) :
    L[t]∈choices (h++L.take t) := by
  induction trace generalizing t with
  | done => simp at bound
  | step h y ys legal trace ih =>
    cases t with
    | zero =>
      simpa only [List.take_zero,List.append_nil,List.getElem_cons_zero] using legal
    | succ t =>
      have b : t<ys.length := by simpa using bound
      have fact := ih t b
      simpa only [List.take_succ_cons,List.getElem_cons_succ,List.append_assoc,List.singleton_append] using fact

/-- Distinctness holds within each actual consecutive eight-draw
host roster because the second occurrence would have been excluded. -/
theorem never_repeat_in_row (trace : LegalTrace [] L)
    {i j : Nat} (hi : i<L.length) (hj : j<L.length)
    (order : i<j) (sameRow : i/8=j/8) : L[i]≠L[j] := by
  have legal := trace.atIndex j hj
  rw [List.nil_append] at legal
  have excluded := ((choices_mem (L.take j) L[j]).mp legal).2
  intro collision
  apply excluded
  have len : (L.take j).length=j := by
    rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt hj)]
  have mi := Nat.mod_add_div i 8
  have mj := Nat.mod_add_div j 8
  have earlier : j-j%8≤i := by omega
  let t := i-(j-j%8)
  have pos : t<(recent (L.take j)).length := by
    rw [recent,List.length_drop,len]
    dsimp [t]
    omega
  have member := List.getElem_mem (l:=recent (L.take j)) (n:=t) pos
  have eq : (recent (L.take j))[t]=L[i] := by
    simp only [recent,List.getElem_drop,List.getElem_take,len]
    have g : j-j%8+t=i := by dsimp [t]; omega
    simp only [g]
  exact collision ▸ (eq ▸ member)

end LegalTrace

end BHPT.SmallCore.DiffuseOwner
