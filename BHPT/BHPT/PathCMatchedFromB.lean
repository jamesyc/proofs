module
public import BHPT.PathCMatchedActual

@[expose] public section

/-! Derive overlap and room at C.3 entirely from genuine B tests and C.1
physical charges. No extra post-odd neighbourhood observation is an input. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore CPrecharge
variable {b m q : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} (S : Sweep A)

theorem Sweep.entryCount (i : Fin m) :
    ((Work.entries S.bills).filter (fun p => p.guest==i)).length =
      column (S.before.map Sigma.fst) i := by
  rw [←List.countP_eq_length_filter]
  unfold column
  -- Reading a visit and then forgetting its occupied labels preserves row IDs.
  have h : (Work.entries S.bills).map Entry.guest =
      (S.bills.map Work.Bill.job).map Work.guest := by
    simp [Work.entries,Work.Bill.entry,List.map_map,Function.comp_def]
  have first : (Work.entries S.bills).countP (fun p => p.guest==i)=
      ((Work.entries S.bills).map Entry.guest).countP (· == i) := by
    rw [List.countP_map]
    rfl
  rw [first,h,(S.jobs.map Work.guest).countP_eq]
  have names : S.W.map Work.guest=S.before.map Sigma.fst := by
    unfold Sweep.before
    rw [List.map_map]
    exact List.map_congr_left fun J h => S.labels.row J h
  rw [names]

theorem Sweep.bannedSites_size (i : Fin m) (one : column (S.before.map Sigma.fst) i≤1) :
    (S.bannedSites i).length≤12 := by
  change (guestBan (Work.entries S.bills) i).length≤1*12
  apply guestBan_length
  · intro D hd
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
    change p.job.length+1≤12
    rw [S.labels.length _ (S.listed hp)]
    unfold originalLength
    cases (C (S.labels.owner p.job).1).kind (S.labels.owner p.job).2 <;> decide
  · rw [S.entryCount]; exact one

theorem Sweep.preC_to_matched_room
    (raw : Fin m→Fin (hostOrder b)→Bool) (a : Fin m)
    (one : column (S.before.map Sigma.fst) a≤1)
    (cap : ∀ x≠L.special,column (visits (Work.entries S.bills)) x≤2*oddRadius (hostOrder b))
    (X : List (Fin (hostOrder b))) (len : X.length≤2) (safe : ∀ x∈X,x≠L.special)
    (room : 64*oddRadius (hostOrder b) < (PathMenu.eligible (k:=0) A.residual (fun _ => raw a) 0 X).length) :
    40*oddRadius (hostOrder b) <
      (PathMenu.eligible (k:=0) S.remainder (fun _ => S.afterFree L raw a) 0 X).length := by
  let ban := S.bannedSites a ++ [L.special]
  have bLen : ban.length≤13 := by
    simp only [ban,List.length_append,List.length_singleton]
    exact Nat.add_le_add_right (S.bannedSites_size a one) 1
  let radius := oddRadius (hostOrder b)
  have edge (x) (h : x∈X) : edgeIncidence x S.edges≤4*radius := by
    have a := paid_incidence (Work.entries S.bills) x
    have b := cap x (safe x h)
    change edgeIncidence x (physical (Work.entries S.bills))≤_
    omega
  have u := PathMenu.eligibility_local_debit A.residual S.edges (fun _ : Fin 1 => raw a)
    ban (4*radius) 0 X edge
  have vacancy : (fun (_ : Fin 1) x => raw a x && !decide (x∈ban))=(fun _ => S.afterFree L raw a) := by
    funext _ x
    apply Bool.eq_iff_iff.mpr
    rw [S.afterFree_true]
    simp [ban,S.mem_bannedSites,List.mem_append,not_or,decide_eq_false_iff_not]
  rw [vacancy] at u
  change (PathMenu.eligible (k:=0) A.residual (fun _ => raw a) 0 X).length ≤
    (PathMenu.eligible (k:=0) S.remainder (fun _ => S.afterFree L raw a) 0 X).length+ban.length+
      X.length*(4*radius) at u
  have xl : X.length*(4*radius)≤8*radius := by
    have h := Nat.mul_le_mul_right (4*radius) len
    simpa [←Nat.mul_assoc] using h
  have r0 := oddRadius_pos (hostOrder b)
  omega

theorem Sweep.pay_matched_from_B
    (raw : Fin m→Fin (hostOrder b)→Bool)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false)
    (special : ∀ a,startAt A a=L.special ∨ stopAt A a=L.special→a∈S.before)
    (odd : ∀ e∈A.residual.edges,e.low=L.special ∨ e.high=L.special→e∈S.edges)
    (d : CropAddress C) (J2 : List (Fin m)) (nd : J2.Nodup)
    (old : ∀ i∈J2,column (S.before.map Sigma.fst) i≤1)
    (cap : ∀ x≠L.special,column (visits (Work.entries S.bills)) x≤2*oddRadius (hostOrder b))
    (stock : ∀ x y,x≠y→x≠L.special→y≠L.special→
      5*oddRadius (hostOrder b)+1≤(J2.filter (fun a =>raw a x && raw a y)).length)
    (supply : ∀ i∈J2,q+1≤(Sweep.originalSevens (C:=C) i).length)
    (wide : 17*oddRadius (hostOrder b)<q)
    (room : ∀ a∈J2,∀ X : List (Fin (hostOrder b)), X.Nodup→X.length≤2→
      (∀ x∈X,x≠L.special)→64*oddRadius (hostOrder b)<
        (PathMenu.eligible (k:=0) A.residual (fun _ => raw a) 0 X).length) :
    ∃ T : Sweep A,Live L T.remainder ∧
      ∃ K : MatchedMenus S L raw,
        T.before=S.before++(List.finRange (S.diagonals L).length).map (fun i => (K.menus i).addr) ∧
        (∀ i,(K.menus i).addr.1∈J2) ∧
        (∀ a,((List.finRange (S.diagonals L).length).countP (fun i => (K.menus i).addr.1==a))≤
          oddRadius (hostOrder b)) ∧
        ∃ P : List (Work.Bill (G:=S.remainder) (g:=m)),
          T.edges=S.edges++physical (Work.entries P) ∧
          T.bills=S.bills++P.map (Work.Bill.lift S.remainder_sub) ∧
          ∀ x,column (visits (Work.entries P)) x≤2*oddRadius (hostOrder b) :=
  S.pay_matched raw closed special odd d J2 nd old cap
    (fun i _ => stock _ _ (L.separate i i) (L.left_active i) (L.right_active i)) supply wide
    (fun a ha X nd len safe => S.preC_to_matched_room raw a (old a ha) cap X len safe (room a ha X nd len safe))

end BHPT.PathCase.StageG
