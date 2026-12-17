module
public import BHPT.SmallCoreAssistedRealize

@[expose] public section

namespace BHPT.SmallCore.Assisted

variable {T : Tree} {H A : Graph w} {old : List (Fin T.order)}
variable (P : PartialEmbedding T.graph H old)

open Classical in
/-- One complete physical assisted system after the seed payments
(bad tests via guards, obligatory nonisolation and any outside site)
are fixed. Good tests spend original withheld tips and finish all
remaining heads simultaneously. -/
theorem pay_system (centers : List (Fin T.order)) (cap : Fin T.order→Nat)
    (seed : List (Payment T w)) (tests : List (Test (Fin w))) (q : Nat) (cover : List (Fin w))
    (centerND : centers.Nodup) (centerOld : centers⊆old)
    (supply : ∀ u∈centers,cap u≤(freeTips T old u).length)
    (oneCap : ∀ u,cap u≤q/1000)
    (seedOK : ∀ r∈seed,legalSpoke (A:=A) P r)
    (seedUnique : (seed.map Prod.fst).Nodup)
    (room : seed.length+(tests.flatMap Test.heads).length≤q)
    (headUnique : (seed.map Prod.snd++tests.flatMap Test.heads).Nodup)
    (fresh : ∀ y∈tests.flatMap Test.heads,y∉old.map P.image)
    (rich : ∀ s∈tests,3*q≤mass centers
      (fun u => if (∀ y∈s.heads,A.Adj (P.image u) y) then cap u else 0))
    (covers : cover⊆(seed.map Prod.snd++tests.flatMap Test.heads)++
      seed.map (fun r => P.image r.1.1))
    (included : A.edges⊆H.edges) :
    ∃ R : List (List (Payment T w)),
      PaidTests Prod.fst (fun t y => A.Adj (P.image t.1) y)
        (ticketRoster T old cap centers) tests R ∧
      ∃ Q : PartialEmbedding T.graph H (old++(seed++R.flatten).map (fun r => r.1.2)),
      ∃ E : List (Edge w),
        E.Nodup ∧ E⊆A.edges ∧ E.length≤q ∧
        (∀ x∈cover,∃ e∈E,endpoint e x) ∧ (∀ x∈old,Q.image x=P.image x) ∧
          ∀ r∈seed++R.flatten,Q.image r.1.2=r.2 := by
  let stock := ticketRoster T old cap centers
  let rel (t : Fin T.order×Fin T.order) (y : Fin w) := A.Adj (P.image t.1) y
  have richStock (s : Test (Fin w)) (sm : s∈tests) : 3*q≤(common stock rel s).length := by
    have hc := common_site_sum (T:=T) (old:=old) (cap:=cap) s
      (fun u y => A.Adj (P.image u) y) supply
    have hr : (common stock rel s).length=_ := hc
    rw [hr]
    exact rich s sm
  have bound : (seed.map Prod.fst).length+(tests.flatMap Test.heads).length≤q := by
    rw [List.length_map]
    exact room
  obtain ⟨R,pay,nd⟩ :=
    good_tests_pay stock (seed.map Prod.fst) Prod.fst rel tests q
      (tickets_nodup T old cap centerND) seedUnique bound richStock
      (fun u => Nat.le_trans (tickets_at_site T old cap centerND u) (oneCap u))
  let total := seed++R.flatten
  have all (r : Payment T w) (hr : r∈total) : legalSpoke (A:=A) P r := by
    rcases List.mem_append.mp hr with hs|hn
    · exact seedOK r hs
    · have h := PaidTests.legal pay hn
      have ht := ticket_spec h.1
      refine ⟨centerOld ht.1,ht.2.1,ht.2.2,?_,h.2⟩
      have mm : r.2∈R.flatten.map Prod.snd := List.mem_map.mpr ⟨r,hn,rfl⟩
      rw [PaidTests.exact_heads pay] at mm
      exact fresh r.2 mm
  have headEq : total.map Prod.snd=seed.map Prod.snd++tests.flatMap Test.heads := by
    rw [List.map_append,PaidTests.exact_heads pay]
  have both : (total.map Prod.fst).Nodup :=
    by simpa only [total,List.map_append] using List.perm_append_comm.nodup_iff.mp nd
  have tips : (total.map (fun r => r.1.2)).Nodup := by
    rw [show (fun r : Payment T w => r.1.2)=Prod.snd∘Prod.fst from rfl,←List.map_map]
    apply List.pairwise_map.mpr
    apply both.imp_of_mem
    intro a b ha hb ne eq
    obtain ⟨r,hr,e⟩ := List.mem_map.mp ha
    obtain ⟨s,hs,f⟩ := List.mem_map.mp hb
    exact ne (e.symm.trans ((original_tip_injective (all r hr).2.1 (all s hs).2.1
      ((congrArg Prod.snd e).trans (eq.trans (congrArg Prod.snd f).symm))).trans f))
  have totalSize : total.length≤q := by
    have hh := congrArg List.length headEq
    simp only [List.length_map,List.length_append] at hh
    omega
  obtain ⟨Q,ag,atHead,spec⟩ := realize P total all tips (headEq.symm ▸ headUnique) included
  refine ⟨R,pay,Q,_,spec.1,spec.2.1,by rwa [spec.2.2.1],?_,ag,atHead⟩
  intro x hx
  rcases List.mem_append.mp (covers hx) with h|h
  · exact spec.2.2.2 x (.inl (headEq.symm ▸ h))
  · have inTotal : x∈total.map (fun r => P.image r.1.1) := by
      rw [List.map_append]
      exact List.mem_append_left _ h
    exact spec.2.2.2 x (.inr inTotal)

end BHPT.SmallCore.Assisted
