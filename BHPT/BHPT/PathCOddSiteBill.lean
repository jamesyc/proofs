module
public import BHPT.PathCOddChecked

@[expose] public section

/-! The fixed-site invoice is exactly the immutable Hall heads, the
opposite endpoints of already anchored paths, and the two endpoints
of each newly reserved original crop. -/
namespace BHPT.PathCase.StageG.OddCatalogue
open BHPT.SmallCore CPrecharge

theorem split_flats {α β : Type} (W : List α) (f g : α→List β) :
    (W.flatMap fun a => f a++g a).Perm ((W.flatMap f)++W.flatMap g) := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    simp only [List.flatMap_cons]
    refine (ih.append_left (f a++g a)).trans ?_
    simpa only [List.append_assoc] using
      (((List.perm_append_comm (l₁:=g a) (l₂:=W.flatMap f)).append_left (f a)).append_right (W.flatMap g))

private theorem flatten_one {α β : Type} (W : List α) (f : α→β) :
    (W.flatMap fun a => [f a])=W.map f := by
  induction W with
  | nil => rfl
  | cons a W ih => simp [ih]

variable {b m t : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} {raw : Fin m→Fin (hostOrder b)→Bool}
variable (J : OddRow m) (P : J.OddReceipt A.residual L.special raw)
variable (M : Fin J.anchored.length→Named A)
  (N : Fin J.passing.length→Named A) (Q : Fin t→Named A)

def precharge (other : Fin J.anchored.length→Fin (hostOrder b)) :=
  (J.roles.map P.head) ++ List.ofFn other

theorem precharge_cap (other : Fin J.anchored.length→Fin (hostOrder b))
    (s : Nat) (h : ∀ x,column (List.ofFn other) x+1≤s) :
    ∀ x,column (precharge J P other) x≤s := by
  intro x
  have one := DHall.column_one P.heads_distinct x
  have cap := h x
  unfold precharge column at *
  rw [List.countP_append]
  omega

theorem precharge_short (other : Fin J.anchored.length→Fin (hostOrder b)) :
    (precharge J P other).length≤2*hostOrder b := by
  have p := P.heads_distinct.length_le_of_subset (show (J.roles.map P.head)⊆List.finRange (hostOrder b)
    from fun i _ => List.mem_finRange i)
  have q := J.roles_length
  unfold precharge
  simp only [List.length_map,List.length_finRange,List.length_ofFn,List.length_append] at p ⊢
  omega

/-- Pay one shared invoice. The two reserve groups must use the same
pay ledger, not two independent copies of a bound at a host. -/
theorem invoice (other : Fin J.anchored.length→Fin (hostOrder b))
    (mSites : ∀ i,((M i).offFixed L.special).Perm [P.head (.anchored i),other i])
    (nSites : ∀ i,(N i).offFixed L.special=
      [leftEnd A (N i).addr,P.head (.passing (i,false)),P.head (.passing (i,true)),rightEnd A (N i).addr])
    (qSites : ∀ i,(Q i).offFixed L.special=[leftEnd A (Q i).addr,rightEnd A (Q i).addr]) :
    (siteBill M L.special++siteBill N L.special++siteBill Q L.special).Perm
      (precharge J P other ++ ((List.ofFn N++List.ofFn Q).flatMap
        fun K => [leftEnd A K.addr,rightEnd A K.addr])) := by
  let A₀ := ((List.finRange J.anchored.length).map OddRow.Role.anchored).map P.head
  let A₁ := List.ofFn other
  let B₀ := ((List.finRange J.passing.length).flatMap fun i =>
      [OddRow.Role.passing (i,false),OddRow.Role.passing (i,true)]).map P.head
  let B₁ := (List.ofFn N).flatMap fun K => [leftEnd A K.addr,rightEnd A K.addr]
  let C := (List.ofFn Q).flatMap fun K => [leftEnd A K.addr,rightEnd A K.addr]
  have ma : (siteBill M L.special).Perm (A₀++A₁) := by
    have block := ofFn_flatMap_perm (fun i => (M i).offFixed L.special)
      (fun i => [P.head (.anchored i),other i]) mSites
    simp only [siteBill,List.flatMap_def,List.map_ofFn,Function.comp_def]
    refine block.trans ?_
    have d := split_flats (List.finRange J.anchored.length)
      (fun i => [P.head (.anchored i)]) (fun i => [other i])
    rw [flatten_one,flatten_one] at d
    simpa [List.flatMap_def,A₀,A₁,List.finRange,List.map_ofFn,Function.comp_def] using d
  have nb : (siteBill N L.special).Perm (B₀++B₁) := by
    have block := ofFn_flatMap_perm (fun i => (N i).offFixed L.special)
      (fun i => [P.head (.passing (i,false)),P.head (.passing (i,true))]++
        [leftEnd A (N i).addr,rightEnd A (N i).addr]) (fun i => by
          rw [nSites i]
          exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _))
    simp only [siteBill,List.flatMap_def,List.map_ofFn,Function.comp_def]
    refine block.trans ?_
    have d := split_flats (List.finRange J.passing.length)
      (fun i => [P.head (.passing (i,false)),P.head (.passing (i,true))])
      (fun i => [leftEnd A (N i).addr,rightEnd A (N i).addr])
    simpa [B₀,B₁,List.map_flatMap,List.finRange,List.flatMap_def,List.map_ofFn,Function.comp_def] using d
  have qc : (siteBill Q L.special).Perm C := by
    simp only [siteBill,C,List.flatMap_def,List.map_ofFn,Function.comp_def,qSites]
    rfl
  refine ((ma.append nb).append qc).trans ?_
  have eq : precharge J P other = A₀++B₀++A₁ := by
    simp [precharge,OddRow.roles,List.map_append,A₀,B₀,A₁]
  rw [eq,List.flatMap_append]
  change (((A₀++A₁)++(B₀++B₁))++C).Perm (((A₀++B₀)++A₁)++(B₁++C))
  simpa only [List.append_assoc] using ((List.perm_append_comm (l₁:=A₁) (l₂:=B₀)).append_left A₀).append_right (B₁++C)

end BHPT.PathCase.StageG.OddCatalogue
