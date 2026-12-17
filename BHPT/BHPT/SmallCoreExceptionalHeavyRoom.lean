module
public import BHPT.SmallCoreExceptionalHeavyRun
public import BHPT.SmallCoreExceptionalPowerRates

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted
variable {w g : Nat}

/-- These budgets read the actual selected and auxiliary sites in the
same book. Distinct original labels may not be reselected to satisfy
either the row or the column bound. -/
theorem physical_heavy_counts (B : HeavyPairBook g (Fin w)) (weights : Fin g→Fin w→Nat)
    {m r K : Nat} (m0 : 0<m) (mUp : m<(r+1)^100)
    (original : ∀ i x,x∈B.atGuest i→largeSite m (weights i x)=true)
    (row : ∀ i,mass (B.atGuest i) (weights i)≤K*m)
    (col : ∀ x,mass (guestAt B x) (fun i => weights i x)≤K*m) :
    (∀ i,(B.atGuest i).length≤K*(r+1)) ∧ (∀ x,(guestAt B x).length≤K*(r+1)) :=
  ⟨fun i => original_heavy_count _ _ m0 mUp (original i) (row i),
   fun x => original_heavy_count _ _ m0 mUp (fun i hi => original i x ((mem_guestAt B x i).mp hi)) (col x)⟩

theorem physical_pair_claims (B : HeavyPairBook g (Fin w)) (weights : Fin g→Fin w→Nat)
    {m r K : Nat} (m0 : 0<m) (mLo : r^100≤m) (mUp : m<(r+1)^100) (ready : 10000*(K+1)≤r)
    (original : ∀ i x,x∈B.atGuest i→largeSite m (weights i x)=true)
    (row : ∀ i,mass (B.atGuest i) (weights i)≤K*m)
    (col : ∀ x,mass (guestAt B x) (fun i => weights i x)≤K*m) :
    (∀ i,10000*(B.pairBan i).length≤m) ∧
    (∀ x,10000*((pairBlockedGuests B x).length*K)≤m) := by
  obtain ⟨a,b⟩ := physical_heavy_counts B weights m0 mUp original row col
  have rails := heavy_cubic_budget mLo ready
  refine ⟨fun i => Nat.le_trans (Nat.mul_le_mul_left _ (B.pair_ban_count _ _ a b i)) rails.1,
    fun x => Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (blocked_count B _ _ a b x))) rails.2⟩


theorem pair_rejected_owner (B : HeavyPairBook g (Fin w)) {x : Fin w} {i : Fin g}
    (bad : x∈B.pairBan i) : i∈pairBlockedGuests B x := by
  obtain ⟨y,yh,m⟩ := List.mem_flatMap.mp bad
  obtain ⟨j,hj,hx⟩ := (B.mem_partners y x).mp m
  exact prior_pair_off B yh ((B.mem_partners x y).mpr ⟨j,hx,hj⟩)

theorem guest_book_mono (B C : HeavyPairBook g (Fin w))
    (holds : ∀ i,B.atGuest i⊆C.atGuest i) (x : Fin w) :
    pairBlockedGuests B x⊆pairBlockedGuests C x := by
  intro i ih
  rcases List.mem_append.mp ih with one|two
  · exact injection_off C (holds i ((mem_guestAt B x i).mp one))
  · obtain ⟨y,hy,iy⟩ := List.mem_flatMap.mp two
    obtain ⟨j,xj,yj⟩ := (B.mem_partners x y).mp hy
    exact prior_pair_off C (holds i ((mem_guestAt B y i).mp iy))
      ((C.mem_partners x y).mpr ⟨j,holds j xj,holds j yj⟩)

/-- Fixed-address rejected heavy moves charge to terminal guests, not
to a number of prefix visits or a supremum over their separate menus. -/
theorem original_blocked_prefix_mass (C : HeavyPairBook g (Fin w)) {τ : Type}
    (older : τ→HeavyPairBook g (Fin w)) (moves : List τ) (i : τ→Fin g)
    (cost : τ→Nat) (x : Fin w) (row col maxGuest : Nat)
    (rCap : ∀ j,(C.atGuest j).length≤row) (cCap : ∀ y,(guestAt C y).length≤col)
    (leaves : ∀ t∈moves,x∈(older t).atGuest (i t) ∨ x∈(older t).pairBan (i t))
    (mono : ∀ t∈moves,∀ j,(older t).atGuest j⊆C.atGuest j)
    (guestCap : ∀ j,mass moves (fun t=>if i t=j then cost t else 0)≤maxGuest) :
    mass moves cost≤(col+(col*row)*col)*maxGuest := by
  apply blocked_mass C x moves i cost row col maxGuest rCap cCap _ guestCap
  intro t tm
  apply guest_book_mono (older t) C (mono t tm) x
  exact (leaves t tm).elim (injection_off (older t)) (pair_rejected_owner (older t))


/-- Three-cell menu rounding. The fixed-size loss allowance covers
old donor contacts, real same-guest occupancy, and the entire pair ban. -/
theorem heavy_cell_margin (m length donor occupied forbidden : Nat)
    (big : 1000000≤m) (wide : m/3≤length)
    (d : 10000*donor≤m) (o : 10000*occupied≤m)
    (f : 10000*forbidden≤m) :
    0<m*333/1000 ∧ m*333/1000+donor+occupied+forbidden≤length := by omega

/-- A prefix with at most the full cell budget can never hit the
heavy stop. Integer means are accepted in the safe upper direction. -/
theorem heavy_cell_no_stop_numbers (m mu cellTotal : Nat)
    (big : 1000000≤m) (mean : mu≤10009*m)
    (cellCap : 3*cellTotal≤m*mu+27*m) :
    cellTotal<(m*333/1000)*(mu+22*m+1-9*m) := by
  let f := m*333/1000
  let M := m*m
  let U := m*mu
  let K := mu+13*m
  have df : 332999*m≤1000000*f := by dsimp [f]; omega
  have den : 998997*m≤3000000*f := by omega
  have r : mu+22*m+1-9*m=K+1 := by dsimp [K]; omega
  rw [r]
  have b : U≤10009*M := by
    simpa only [U,M,Nat.mul_left_comm m 10009] using Nat.mul_le_mul_left m mean
  have g : 1000000*m≤M := by
    exact Nat.mul_le_mul_right m big
  have u : m*K=U+13*M := by
    dsimp [K,U,M]; rw [Nat.mul_add,Nat.mul_left_comm m 13]
  have lo : 998997*(U+13*M)≤3000000*(f*K) := by
    have x := Nat.mul_le_mul_right K den
    rw [Nat.mul_assoc,Nat.mul_assoc,u] at x
    exact x
  have hi : 3000000*cellTotal≤1000000*(U+27*m) :=
    by simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_left 1000000 cellCap
  have strict : 1000000*(U+27*m)<998997*(U+13*M) := by omega
  have meets : 3000000*cellTotal<3000000*(f*K) :=
    Nat.lt_of_le_of_lt hi (Nat.lt_of_lt_of_le strict lo)
  exact Nat.lt_of_lt_of_le ((Nat.mul_lt_mul_left (by decide : 0<3000000)).mp meets)
    (Nat.mul_le_mul_left f (Nat.le_succ K))


open RegularGreedy
variable {T : Tree}

theorem heavy_match_paid_cells {cell : Fin T.order→List (Fin w)}
    {kind : Fin T.order→Fin 3} {C : Fin 3→List (Fin w)} {floor : Nat}
    {L : List (Move w)} {xs : List (Fin T.order)}
    (fit : HeavyCellMatch cell floor L xs) (rate : Fin T.order→Nat)
    (chart : ∀ x,cell x=C (kind x))
    (apart : ∀ i j,i≠j→∀ z∈C i,z∉C j)
    (exactWeights : L.map Move.weight=xs.map rate)
    (legal : ∀ e∈L,e.host∈e.allowed) (c : Fin 3) :
    weight (L.filter (inCell (C c)))=mass (xs.filter (fun x=>decide (kind x=c))) rate := by
  induction fit with
  | nil => rfl
  | @cons e x L xs h step ih =>
    have loc : e.host∈C (kind x) := chart x ▸ h.1 (legal e List.mem_cons_self)
    have rest := ih (List.cons.inj exactWeights).2 (fun e' h=>legal e' (List.mem_cons_of_mem _ h))
    have eqw := (List.cons.inj exactWeights).1
    by_cases is : kind x=c
    · have hC := is ▸ loc
      simp only [List.filter_cons, inCell, hC, decide_true, is]
      change e.weight+weight _=rate x+mass _ _
      rw [rest,eqw]
    · have miss := apart (kind x) c is _ loc
      simp only [List.filter_cons,inCell,miss,decide_false,is]
      exact rest

theorem legal_chosen {S : Fin w→Nat} {L : List (Move w)} (law : Legal S L) :
    ∀ e∈L,e.host∈e.allowed := by
  induction law with
  | done => simp
  | step _ e _ h _ _ ih =>
    intro a ha
    exact (List.mem_cons.mp ha).elim (fun eq=>eq.symm ▸ h) (ih _)

theorem matched_menu {cell : Fin T.order→List (Fin w)}
    {kind : Fin T.order→Fin 3} {C : Fin 3→List (Fin w)} {floor : Nat}
    {L : List (Move w)} {xs : List (Fin T.order)} (fit : HeavyCellMatch cell floor L xs)
    (chart : ∀ x,cell x=C (kind x))
    (apart : ∀ i j,i≠j→∀ z∈C i,z∉C j)
    (leg : ∀ e∈L,e.host∈e.allowed) (c : Fin 3) :
    ∀ e∈L,e.host∈C c→(floor≤e.allowed.length ∧ e.allowed.Nodup ∧ e.allowed⊆C c) := by
  induction fit with
  | nil => simp
  | @cons e u K us h _ ih =>
    intro r rm here
    rcases List.mem_cons.mp rm with he|rr
    · subst r
      have z : e.host∈C (kind u) := chart u ▸ h.1 (leg e List.mem_cons_self)
      have eq : kind u=c := Decidable.byContradiction (fun no=>apart _ _ no _ z here)
      exact ⟨h.2.1,h.2.2,(chart u).trans (congrArg C eq) ▸ h.1⟩
    · exact ih (fun a am => leg a (List.mem_cons_of_mem _ am)) r rr here

/-- No stopped heavy prefix can exceed its own cell's mean plus
22m. The only size input is the *original* charged cell prefix. -/
theorem measured_heavy_prefix_upper {cell : Fin T.order→List (Fin w)}
    {kind : Fin T.order→Fin 3} {C : Fin 3→List (Fin w)} {m mu : Nat}
    {L : List (Move w)} {xs : List (Fin T.order)}
    (fit : HeavyCellMatch cell (m*333/1000) L xs) (rate : Fin T.order→Nat)
    (big : 1000000≤m) (muCap : mu≤10009*m)
    (chart : ∀ x,cell x=C (kind x))
    (nd : ∀ c,(C c).Nodup)
    (apart : ∀ i j,i≠j→∀ z∈C i,z∉C j)
    (exactWeights : L.map Move.weight=xs.map rate)
    (law : Legal (fun _ => 0) L) (jump : ∀ e∈L,e.weight≤9*m)
    (stock : ∀ c,3*mass (xs.filter (fun x=>decide (kind x=c))) rate≤m*mu+27*m)
    (x : Fin w) (c : Fin 3) (hx : x∈C c) :
    final (fun _=>0) L x≤mu+22*m := by
  have leg := legal_chosen law
  have all := matched_menu fit chart apart leg c
  have t := heavy_match_paid_cells fit rate chart apart exactWeights leg c
  have cnd := nd c
  have mz : mass (C c) (fun _=>0)=0 := by rw [mass_const]; simp
  exact cell_upper law (C c) cnd _ _ _ jump (fun e em ec => (all e em ec).1)
    (fun e em ec => (all e em ec).2)
    (by rw [mz,Nat.zero_add,t]; exact heavy_cell_no_stop_numbers _ _ _ big muCap (stock c))
    x hx (Nat.zero_le _)


/-- The finite arithmetic form of the heavy lower estimate.
The omission allowance is much larger than the budget left by the
joint pair/injection spend and the constant donor-edge loss. -/
theorem heavy_cell_lower_numbers {m mu size total loss : Nat}
    (big : 1000000≤m) (lo : 10*m≤mu) (hi : mu≤10009*m)
    (smallCell : size≤m/3+1)
    (cellMass : m*mu≤3*total+27*m) (omitted : 1000*loss≤m*m) :
    size*(mu-10*m+9*m)+loss≤total := by
  have e : mu-10*m+9*m=mu-m := by omega
  rw [e]
  let M := m*m
  let U := m*mu
  have whole : m*(mu-m)=U-M := by
    rw [Nat.mul_sub_left_distrib]
  have t : 3*(size*(mu-m))≤(m+3)*(mu-m) := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (show 3*size≤m+3 by omega)
  rw [Nat.add_mul,whole] at t
  have mμ : M≤U := Nat.mul_le_mul_left _ (show m≤mu by omega)
  have u0 : 1000000*m≤M := Nat.mul_le_mul_right _ big
  have rest : 3*(mu-m)≤30027*m := by omega
  have d : 3*loss+30054*m≤M := by omega
  omega


theorem matched_recipient {cell : Fin T.order→List (Fin w)}
    {kind : Fin T.order→Fin 3} {C : Fin 3→List (Fin w)} {floor : Nat}
    {L : List (Move w)} {xs : List (Fin T.order)} (fit : HeavyCellMatch cell floor L xs)
    (chart : ∀ x,cell x=C (kind x)) (leg : ∀ e∈L,e.host∈e.allowed) :
    ∀ e∈L,∃ k,e.host∈C k ∧ e.allowed⊆C k := by
  induction fit with
  | nil => simp
  | @cons f u K us h _ ih =>
    intro e em
    rcases List.mem_cons.mp em with he|rr
    · subst e
      exact ⟨kind u,chart u ▸ h.1 (leg f List.mem_cons_self),chart u ▸ h.1⟩
    · exact ih (fun j jm=>leg j (List.mem_cons_of_mem _ jm)) e rr

/-- The chosen heavy tape satisfies its lower load once the fixed
address has been charged for all omitted weight. -/
theorem measured_heavy_final_lower {cell : Fin T.order→List (Fin w)}
    {kind : Fin T.order→Fin 3} {C : Fin 3→List (Fin w)} {m mu : Nat}
    {L : List (Move w)} {xs : List (Fin T.order)}
    (fit : HeavyCellMatch cell (m*333/1000) L xs) (rate : Fin T.order→Nat)
    (big : 1000000≤m) (muCap : mu≤10009*m)
    (chart : ∀ x,cell x=C (kind x)) (nd : ∀ c,(C c).Nodup)
    (apart : ∀ i j,i≠j→∀ z∈C i,z∉C j)
    (exactWeights : L.map Move.weight=xs.map rate)
    (law : Legal (fun _ => 0) L) (jump : ∀ e∈L,e.weight≤9*m)
    (x : Fin w) (c : Fin 3) (hx : x∈C c) (small : (C c).length≤m/3+1)
    (massLow : m*mu≤3*mass (xs.filter (fun u=>decide (kind u=c))) rate+27*m)
    (missed : 1000*weight ((L.filter (inCell (C c))).filter (fun e=> !allowedAt x e))≤m*m) :
    mu-10*m≤final (fun _=>0) L x := by
  by_cases hμ : 10*m≤mu
  · have leg := legal_chosen law
    have f (e : Move w) (em : e∈L) (ex : x∈e.allowed) : e.host∈C c := by
      obtain ⟨k,kh,sub⟩ := matched_recipient fit chart leg e em
      have eq := Decidable.byContradiction (fun no : k≠c => apart k c no x (sub ex) hx)
      exact eq ▸ kh
    have wt := heavy_match_paid_cells fit rate chart apart exactWeights leg c
    exact cell_lower law (C c) (nd c) x (9*m)
      (weight ((L.filter (inCell (C c))).filter (fun e=> !allowedAt x e))) (mu-10*m)
      (List.length_pos_of_mem hx) jump f (Nat.le_refl _)
      (wt.symm ▸ heavy_cell_lower_numbers big hμ muCap small massLow missed)
  · have c0 : mu-10*m=0 := by omega
    rw [c0]
    exact Nat.zero_le _

end BHPT.SmallCore.ExceptionalSelected
