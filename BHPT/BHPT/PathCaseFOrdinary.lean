module
public import BHPT.PathChestLiveMenu

@[expose] public section

namespace BHPT.PathCase.FProgram
open SmallCore
variable {v g t : Nat} {G : Graph v} (J : FProgram v g t)

def staticGate (side : Fin v→Bool) (a : Fin g) (c : Bool) (_ : Fin 12) (x : Fin v) :=
  J.free a x && (side x == c)

/-- The old E-side menus and the maximum actual per-guest request
count. The full-room bound separately pays the extra saturation
list while balancing; take reserve zero for ordinary routing. -/
structure MenuStock (G : Graph v) (side : Fin v→Bool) (C reserve : Nat) : Prop where
  quotas : ∀ a,((List.finRange t).filter fun i => J.guest i==a).length≤C
  room : ∀ i c (Y : List (Fin v)), Y.Nodup → Y.length≤2 → (∀ y∈Y, J.visible i y) →
    12+12*C+4*g+reserve <
      (PathMenu.eligible G (J.staticGate side (J.guest i) c) (0:Fin 12) Y).length

private theorem signed_perm (s : Fin v→Bool) (x : Fin v)
    {A B : List (Fin v×Fin v)} (p : A.Perm B) :
    signedJobs s x A=signedJobs s x B := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [signedJobs] at ih ⊢; exact ih
  | swap a b X => simp [signedJobs,Int.add_left_comm]
  | trans p q ih iq => exact ih.trans iq

private theorem physical_perm (s : Fin v→Bool) (x : Fin v)
    {A B : List (Edge v)} (p : A.Perm B) :
    signedStock s x A=signedStock s x B := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [signedStock] at ih ⊢; exact ih
  | swap a b X => simp [signedStock,Int.add_left_comm]
  | trans p q ih iq => exact ih.trans iq

namespace Prefix
variable {J}

def remainderJobs (P : J.Prefix G) : List (Fin v×Fin v) := P.left.map J.ends
def discrepancy (P : J.Prefix G) (side : Fin v→Bool) (pending3 : List (Fin v×Fin v)) (x : Fin v) :=
  FDiscrepancy side P.current pending3 P.remainderJobs x

theorem room_after (P : J.Prefix G) (p : FPattern) (i : Fin t) (side : Fin v→Bool)
    (swap : Bool) (C reserve : Nat) (H : J.MenuStock G side C reserve)
    (extra : List (Fin v)) (extraC : extra.length≤reserve)
    (k : Fin 12) (Y : List (Fin v)) (Yd : Y.Nodup) (Yl : Y.length≤2)
    (visible : ∀ y∈Y, J.visible i y) :
    12 < (PathMenu.eligible P.current
      (p.legalFree (fun x => J.free (J.guest i) x && !decide (x∈P.banned (J.guest i)++extra)) side swap)
      k Y).length := by
  let ban := P.banned (J.guest i)++extra
  have h := H.room i (p.side k != swap) Y Yd Yl visible
  let before := (PathMenu.eligible G (p.legalFree (J.free (J.guest i)) side swap) k Y).length
  change 12+12*C+4*g+reserve < before at h
  have w := PathMenu.eligible_debits G P.paidEdges (p.legalFree (J.free (J.guest i)) side swap)
    ban (2*g) (FRoute.damage (P.paid.map (Entry.route J)) P.noGuestReuse) k Y
  let after := (PathMenu.eligible P.current
      (p.legalFree (fun x => J.free (J.guest i) x && !decide (x∈ban)) side swap) k Y).length
  have e : (fun u x => p.legalFree (J.free (J.guest i)) side swap u x && !decide (x∈ban)) =
      p.legalFree (fun x => J.free (J.guest i) x && !decide (x∈ban)) side swap := by
    funext a b
    simp only [FPattern.legalFree]
    ac_rfl
  rw [e] at w
  change before≤after+ban.length+Y.length*(2*g) at w
  change 12<after
  have b : ban.length≤12*C+reserve := by
    change (P.banned (J.guest i)++extra).length≤_
    rw [List.length_append]
    exact Nat.add_le_add (P.length_ban _ C (H.quotas _)) extraC
  have y := Nat.mul_le_mul_right (2*g) Yl
  omega

theorem push_live_remainder (P : J.Prefix G) (A : J.Entry G) (m : A.id∈P.left)
    (live : A.trace.edges⊆P.current.edges)
    (avoid : ∀ x,A.trace.interior x→x∉P.banned (J.guest A.id))
    (R : Run P.current 11) (edge : A.trace.edges=R.edges) :
    ((P.push A m live avoid).current.edges).Perm (GraphRemainder P.current R.edges).edges := by
  have h := (P.push_physical A m live avoid).symm.trans R.exact_remove
  rw [edge] at h
  exact (List.perm_append_right_iff R.edges).mp h

theorem replace_discrepancy (P : J.Prefix G) (A : J.Entry G) (m : A.id∈P.left)
    (live : A.trace.edges⊆P.current.edges)
    (avoid : ∀ x,A.trace.interior x→x∉P.banned (J.guest A.id))
    (R : Run P.current 11) (edge : A.trace.edges=R.edges) (side : Fin v→Bool)
    (pending3 : List (Fin v×Fin v)) (x : Fin v) :
    (P.push A m live avoid).discrepancy side pending3 x =
      FDiscrepancy side (GraphRemainder P.current R.edges) pending3
        (P.push A m live avoid).remainderJobs x := by
  unfold discrepancy FDiscrepancy
  rw [physical_perm side x (P.push_live_remainder A m live avoid R edge)]

theorem old_discrepancy_as_cons (P : J.Prefix G) (A : J.Entry G) (m : A.id∈P.left)
    (live : A.trace.edges⊆P.current.edges)
    (avoid : ∀ x,A.trace.interior x→x∉P.banned (J.guest A.id))
    (side : Fin v→Bool) (pending3 : List (Fin v×Fin v)) (x : Fin v) :
    FDiscrepancy side P.current pending3
      (J.ends A.id::(P.push A m live avoid).remainderJobs) x =
      P.discrepancy side pending3 x := by
  unfold discrepancy FDiscrepancy remainderJobs
  have h := (P.push_requests A m live avoid).map J.ends
  simp only [List.map_cons] at h
  rw [signed_perm side x h]

end Prefix

namespace FPattern
open BHPT.PathCase.FPattern

def ordinaryShape (a b : Bool) : FPattern :=
  if a=b then .ordinaryMinus else .ordinaryAcross

theorem ordinaryShape_ok :
    ∀ a b : Bool, let p := ordinaryShape a b
      p.positive=none ∧ p.negative=none ∧ a=(p.side 0 != a) ∧ b=(p.side 11 != a) := by decide

end FPattern

namespace Prefix
variable {J}

theorem ordinary_step (P : J.Prefix G) (side : Fin v→Bool)
    (pending3 : List (Fin v×Fin v)) (C reserve : Nat) (H : J.MenuStock G side C reserve)
    (i : Fin t) (hi : i∈P.left) :
    ∃ Q : J.Prefix G, Q.left.length+1=P.left.length ∧ P.paid⊆Q.paid ∧
      ∀ x,Q.discrepancy side pending3 x=P.discrepancy side pending3 x := by
  let a := (J.ends i).1
  let b := (J.ends i).2
  let p := FPattern.ordinaryShape (side a) (side b)
  have h := FPattern.ordinaryShape_ok (side a) (side b)
  change p.positive=none ∧ p.negative=none ∧ side a=(p.side 0 != side a) ∧ side b=(p.side 11 != side a) at h
  let named (j : Fin 12) := if j=0 then a else b
  have exactly (j : Fin 12) : j∈p.fixedList ↔ j=0∨j=11 := by
    rw [FPattern.fixed_mem,FPattern.fixed,h.1,h.2.1]
    simp
  have n0 : named 0=a := by simp [named]
  have n11 : named 11=b := by simp [named,show (11:Fin 12)≠0 by decide]
  have apart := J.apart i
  have fixInj : ∀ x∈p.fixedList,∀ y∈p.fixedList,named x=named y→x=y := by
    intro x hx y hy d
    rcases (exactly x).mp hx with rfl|rfl <;> rcases (exactly y).mp hy with rfl|rfl <;>
      simp only [n0,n11] at d <;> grind
  have fside (x : Fin 12) (hf : x∈p.fixedList) :
      side (named x)=(p.side x != side a) := by
    rcases (exactly x).mp hf with rfl|rfl
    · exact n0 ▸ h.2.2.1
    · exact n11 ▸ h.2.2.2
  let avail (x : Fin v) := J.free (J.guest i) x && !decide (x∈P.banned (J.guest i)++[])
  obtain ⟨R,hfix,hfree,hs⟩ := p.select_supported P.current named fixInj avail side (side a)
    fside (J.visible i)
    (fun z hz => by
      rcases (exactly z).mp hz with rfl|rfl
      · exact .inl n0
      · exact .inr (.inl n11))
    (fun _ h => .inr (.inr (Bool.and_eq_true_iff.mp h).1))
    (fun z _ Y Yn Yl => P.room_after p i side (side a) C reserve H [] (by simp) z Y Yn Yl)
  have endpoints : R.site 0=a ∧ R.site 11=b := ⟨
    (hfix 0 p.endpoint_in_fixed.1).trans n0,
    (hfix 11 p.endpoint_in_fixed.2).trans n11⟩
  let lift := P.lift R
  have free (x : Fin v) (hx : lift.interior x) :
      J.free (J.guest i) x=true ∧ x∉P.banned (J.guest i) := by
    obtain ⟨z,lo,hi,sz⟩ := hx
    have nz : z∉p.fixedList := by
      intro h
      rcases (exactly z).mp h with q|q
      · have e := congrArg (fun i : Fin 12 => i.val) q
        change z.val=0 at e
        omega
      · have e := congrArg (fun i : Fin 12 => i.val) q
        change z.val=11 at e
        omega
    have yes := Bool.and_eq_true_iff.mp (hfree z nz)
    change R.site z=x at sz
    rw [sz] at yes
    have q : x∉P.banned (J.guest i) := by simpa using yes.2
    exact ⟨yes.1,q⟩
  let A : J.Entry G := ⟨i,lift,.inl endpoints,fun x hx => (free x hx).1⟩
  have m : A.id∈P.left := hi
  have e : A.trace.edges=R.edges := Run.lift_edges R P.current_sub
  have live : A.trace.edges⊆P.current.edges := e.symm ▸ R.edges_sub
  have av (x) (h : A.trace.interior x) := (free x h).2
  let Q := P.push A m live av
  have l := (P.push_requests A m live av).length_eq
  change Q.left.length+1=P.left.length at l
  refine ⟨Q,l,fun _ m => List.mem_cons_of_mem _ m,?_⟩
  intro x
  rw [show Q.discrepancy side pending3 x =
    FDiscrepancy side (GraphRemainder P.current R.edges) pending3 Q.remainderJobs x from
      P.replace_discrepancy A m live av R e side pending3 x]
  have q := p.pays_ordinary side R (side a) hs pending3 Q.remainderJobs h.1 h.2.1 x
  have ep : R.site (Fin.last 11)=b := endpoints.2
  rw [q,endpoints.1,ep]
  exact P.old_discrepancy_as_cons A m live av side pending3 x

/-- When correction has reached zero, route every remaining true
eleven-edge path. The disjoint allocations and exact discrepancy
are preserved for every iteration, not only at selected samples. -/
theorem ordinary_finish (P : J.Prefix G) (side : Fin v→Bool)
    (pending3 : List (Fin v×Fin v)) (C reserve : Nat) (H : J.MenuStock G side C reserve) :
    ∃ Q : J.Prefix G, Q.left=[] ∧ P.paid⊆Q.paid ∧
      ∀ x,Q.discrepancy side pending3 x=P.discrepancy side pending3 x := by
  have run (q : Nat) : ∀ A : J.Prefix G, A.left.length=q →
      ∃ Q : J.Prefix G, Q.left=[] ∧ A.paid⊆Q.paid ∧
        ∀ x,Q.discrepancy side pending3 x=A.discrepancy side pending3 x := by
    induction q with
    | zero => intro A z; exact ⟨A,List.length_eq_zero_iff.mp z,fun _ a => a,fun _ => rfl⟩
    | succ q ih =>
      intro A len
      obtain ⟨i,hi⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<A.left.length)
      obtain ⟨B,h,m,d⟩ := A.ordinary_step side pending3 C reserve H i hi
      obtain ⟨Q,z,Qp,eq⟩ := ih B (by omega)
      exact ⟨Q,z,fun _ a => Qp (m a),fun x => (eq x).trans (d x)⟩
  exact run P.left.length P rfl

end Prefix
end FProgram
end BHPT.PathCase
