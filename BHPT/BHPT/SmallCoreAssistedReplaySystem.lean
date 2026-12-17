module
public import BHPT.SmallCoreAssistedReplayStock

@[expose] public section

namespace BHPT.SmallCore.Assisted

variable {T : Tree} {H B : Graph w} {old : List (Fin T.order)}
variable (P : PartialEmbedding T.graph H old)

/-- Original leaf IDs and their selected host addresses, with no
reconstruction from abstract degree counts. -/
structure PaidOriginal (F : DirectedSystem w) (extra : List (Fin T.order))
    (Q : PartialEmbedding T.graph H (old++extra)) where
  rows : List (Payment T w)
  extraExact : extra=rows.map (fun row => row.1.2)
  orientation : F=directed P rows
  distinct : (rows.map (fun row => row.1.2)).Nodup
  owner : ∀ row∈rows,row.1.1∈old ∧ row.1.2∈withheldLeaves T.graph row.1.1 ∧ row.1.2∉old
  host : ∀ row∈rows,Q.image row.1.2=row.2

open Classical in
/-- Exact physical realization of one assisted system with its next
guard state. This strengthens the plain coverage result: its named
row is retained, every future-pair proof uses the *actual* selected
ticket centers, and the debit can be appended without guessing a new
edge list. -/
theorem pay_system_replay_original (paid : List (Edge w)) (past : DirectedSystem w) (pastNL : noLoops past)
    (pastKnown : orientedDebit past pastNL⊆paid)
    (q r : Nat) (future : List (Fin w×Fin w)) (state : GuardRun future past q r)
    (g₀ g₁ : Fin T.order) (guards : g₀≠g₁) (g₀old : g₀∈old) (g₁old : g₁∈old)
    (pastLeft : neverCenter past (P.image g₀)) (pastRight : neverCenter past (P.image g₁))
    (centers : List (Fin T.order)) (cap : Fin T.order→Nat)
    (seed : List (Payment T w)) (forced : List (Fin T.order×Fin w))
    (bad tests : List (Test (Fin w))) (cover : List (Fin w))
    (literalSeed : seed.map (fun u => (u.1.1,u.2))=
      forced++bad.flatMap (badTarget (A:=debitForest B paid) P g₀ g₁))
    (centerND : centers.Nodup) (centerOld : centers⊆old)
    (supply : ∀ u∈centers,cap u≤(freeTips T old u).length)
    (oneCap : ∀ u,cap u≤q/1000)
    (seedStock : ∀ u∈seed,u.1∈siteTickets T old cap u.1.1)
    (seedOK : ∀ u∈seed,legalSpoke (A:=debitForest B paid) P u)
    (seedUnique : (seed.map Prod.fst).Nodup)
    (room : seed.length+(tests.flatMap Test.heads).length≤q)
    (headUnique : (seed.map Prod.snd++tests.flatMap Test.heads).Nodup)
    (fresh : ∀ y∈tests.flatMap Test.heads,y∉old.map P.image)
    (rich : ∀ s∈tests,3*q≤mass centers
      (fun u => if (∀ y∈s.heads,(debitForest B paid).Adj (P.image u) y) then cap u else 0))
    (covers : cover⊆(seed.map Prod.snd++tests.flatMap Test.heads)++
      seed.map (fun u => P.image u.1.1))
    (included : (debitForest B paid).edges⊆H.edges)
    (pairPartition : ∀ p∈future,p.1≠p.2 ∧ (Test.pair p.1 p.2∈bad ∨ Test.pair p.1 p.2∈tests))
    (coolSeed : ∀ u∈seed,outDegree past (P.image u.1.1)<q/3)
    (coolCenter : ∀ u∈centers,outDegree past (P.image u)<q/3)
    (quietSeed : ∀ u∈seed,∀ p∈future,P.image u.1.1≠p.1 ∧ P.image u.1.1≠p.2)
    (quietCenter : ∀ u∈centers,∀ p∈future,P.image u≠p.1 ∧ P.image u≠p.2) :
    ∃ F : DirectedSystem w,∃ loop : noLoops F,∃ extra,
      ∃ Q : PartialEmbedding T.graph H (old++extra),
        GuardRun future (past++F) q (r+1) ∧
        (orientedDebit F loop).Nodup ∧ orientedDebit F loop⊆(debitForest B paid).edges ∧
        (orientedDebit F loop).length≤q ∧
        (∀ x∈cover,∃ e∈orientedDebit F loop,endpoint e x) ∧
        (∀ x∈old,Q.image x=P.image x) ∧
        Nonempty (PaidOriginal P F extra Q) := by
  let A := debitForest B paid
  let stock := ticketRoster T old cap centers
  let rel (t : Fin T.order×Fin T.order) (y : Fin w) := A.Adj (P.image t.1) y
  have richStock (s : Test (Fin w)) (sm : s∈tests) : 3*q≤(common stock rel s).length := by
    have hc := common_site_sum (T:=T) (old:=old) (cap:=cap) s
      (fun u y => A.Adj (P.image u) y) supply
    have hr : (common stock rel s).length=_ := hc
    rw [hr]
    exact rich s sm
  have bound : (seed.map Prod.fst).length+(tests.flatMap Test.heads).length≤q := by
    rwa [List.length_map]
  obtain ⟨R,save,nd⟩ := good_tests_full stock (seed.map Prod.fst) Prod.fst rel tests q
    (tickets_nodup T old cap centerND) seedUnique bound richStock
    (fun u => Nat.le_trans (tickets_at_site T old cap centerND u) (oneCap u))
  let total := seed++R.flatten
  have pay := save.forget
  have all (u : Payment T w) (um : u∈total) : legalSpoke (A:=A) P u := by
    rcases List.mem_append.mp um with hs|hn
    · exact seedOK u hs
    · have h := PaidTests.legal pay hn
      have ht := ticket_spec h.1
      refine ⟨centerOld ht.1,ht.2.1,ht.2.2,?_,h.2⟩
      have mm : u.2∈R.flatten.map Prod.snd := List.mem_map.mpr ⟨u,hn,rfl⟩
      rw [PaidTests.exact_heads pay] at mm
      exact fresh u.2 mm
  have allStock (u : Payment T w) (um : u∈total) : u.1∈siteTickets T old cap u.1.1 := by
    rcases List.mem_append.mp um with hs|hn
    · exact seedStock u hs
    · have info := (PaidTests.legal pay hn).1
      obtain ⟨s,_,chosen⟩ := List.mem_flatMap.mp info
      exact (site_ticket_spec chosen).1.symm ▸ chosen
  have headEq : total.map Prod.snd=seed.map Prod.snd++tests.flatMap Test.heads := by
    rw [List.map_append,PaidTests.exact_heads pay]
  have both : (total.map Prod.fst).Nodup :=
    by simpa only [total,List.map_append] using List.perm_append_comm.nodup_iff.mp nd
  have tips : (total.map (fun u => u.1.2)).Nodup := by
    rw [show (fun u : Payment T w => u.1.2)=Prod.snd∘Prod.fst from rfl,←List.map_map]
    apply List.pairwise_map.mpr
    apply both.imp_of_mem
    intro a b ha hb ne eq
    obtain ⟨u,um,e⟩ := List.mem_map.mp ha
    obtain ⟨s,sm,f⟩ := List.mem_map.mp hb
    exact ne (e.symm.trans ((original_tip_injective (all u um).2.1 (all s sm).2.1
      ((congrArg Prod.snd e).trans (eq.trans (congrArg Prod.snd f).symm))).trans f))
  let F := directed P total
  have loop : noLoops F := directed_noLoops P total all
  have heads : (F.map Prod.snd).Nodup := by
    change ((directed P total).map Prod.snd).Nodup
    rw [actual_head_list,headEq]
    exact headUnique
  have headLen : total.length≤q := by
    have l := congrArg List.length headEq
    simp only [List.length_map,List.length_append] at l
    omega
  have qLen : F.length≤q := by simpa [F,directed] using headLen
  have capOK := directed_cap P total cap allStock both all oneCap
  have cool (a : Fin w×Fin w) (am : a∈F) : outDegree past a.1<q/3 := by
    obtain ⟨u,um,rfl⟩ := List.mem_map.mp am
    exact (List.mem_append.mp um).elim (coolSeed u)
      (fun h => coolCenter u.1.1 (ticket_spec (PaidTests.legal pay h).1).1)
  have quiet (a : Fin w×Fin w) (am : a∈future) : neverCenter F a.1 ∧ neverCenter F a.2 := by
    have check (s : Fin w×Fin w) (sm : s∈F) : s.1≠a.1 ∧ s.1≠a.2 := by
      obtain ⟨u,um,rfl⟩ := List.mem_map.mp sm
      exact (List.mem_append.mp um).elim (fun h => quietSeed u h a am)
        (fun h => quietCenter u.1.1 (ticket_spec (PaidTests.legal pay h).1).1 a am)
    exact ⟨fun s sm => (check s sm).1,fun s sm => (check s sm).2⟩
  have receive (p : Fin w×Fin w) (pm : p∈future) : Nonempty (PairReceipt past F p.1 p.2) := by
    rcases (pairPartition p pm).2 with a|b
    · exact actual_bad_pair P (E:=past) g₀old g₁old guards pastLeft pastRight bad forced seed R.flatten literalSeed
        a (state.never p pm).1 (state.never p pm).2
    · exact actual_good_pair P past pastNL paid pastKnown stock tests R seed save
        (pairPartition p pm).1 b
        (fun u h => centerOld (ticket_spec (PaidTests.legal pay h).1).1)
  have after := guard_replay state heads qLen capOK cool quiet receive
  obtain ⟨Q,ho,arrival,spec⟩ := realize P total all tips (headEq.symm ▸ headUnique) included
  let E := total.attach.map (fun a => paidEdge P ⟨a.val,all a.val a.property⟩)
  have perm : (orientedDebit F loop).Perm E := by
    have mem : ∀ e,e∈orientedDebit F loop↔e∈E :=
      fun e => ⟨directed_actual_name P total all,actual_directed_name P total all⟩
    have dnd : F.Nodup := List.Pairwise.of_map Prod.snd (fun _ _ h eq => h (congrArg Prod.snd eq)) heads
    have sval : (F.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
    have attr : F.attach.Nodup := List.Pairwise.of_map Subtype.val
      (fun _ _ h eq => h (congrArg Subtype.val eq)) sval
    have nD : (orientedDebit F loop).Nodup := by
      apply List.Pairwise.map _ _ attr
      intro a b ne eq
      have names : Orientation.name (a.val.1,a.val.2)=Orientation.name (b.val.1,b.val.2) :=
        (Leaf.name_ofDistinct _).symm.trans ((congrArg Subtype.val eq).trans (Leaf.name_ofDistinct _))
      have rooms (z : {p // p∈F}) : z.val.1∈old.map P.image ∧ z.val.2∉old.map P.image := by
        obtain ⟨u,um,key⟩ := List.mem_map.mp z.property
        have tr := all u um
        exact ⟨(congrArg Prod.fst key) ▸ List.mem_map.mpr ⟨u.1.1,tr.1,rfl⟩,
          (congrArg Prod.snd key) ▸ tr.2.2.2.1⟩
      rcases Leaf.sorted_name_inj names with ⟨a1,a2⟩|⟨a1,a2⟩
      · exact ne (Subtype.ext (Prod.ext a1 a2))
      · exact (rooms b).2 (a1 ▸ (rooms a).1)
    exact (List.perm_ext_iff_of_nodup nD spec.1).mpr mem
  refine ⟨F,loop,_,Q,after,perm.nodup_iff.mpr spec.1,?_,?_,?_,ho,⟨⟨total,rfl,rfl,tips,
    (fun row hm => ⟨(all row hm).1,(all row hm).2.1,(all row hm).2.2.1⟩),arrival⟩⟩⟩
  · exact fun x h => spec.2.1 (perm.mem_iff.mp h)
  · rw [perm.length_eq,spec.2.2.1]
    exact headLen
  · intro x h
    have hit := covers h
    have union : x∈total.map Prod.snd ∨ x∈total.map (fun u => P.image u.1.1) := by
      rcases List.mem_append.mp hit with q|c
      · exact .inl (headEq.symm ▸ q)
      · exact .inr (by rw [List.map_append]; exact List.mem_append_left _ c)
    obtain ⟨e,em,edge⟩ := spec.2.2.2 x union
    exact ⟨e,perm.mem_iff.mpr em,edge⟩

open Classical in
/-- Compatibility entry point for callers that only need the physical debit. -/
theorem pay_system_replay (paid : List (Edge w)) (past : DirectedSystem w) (pastNL : noLoops past)
    (pastKnown : orientedDebit past pastNL⊆paid)
    (q r : Nat) (future : List (Fin w×Fin w)) (state : GuardRun future past q r)
    (g₀ g₁ : Fin T.order) (guards : g₀≠g₁) (g₀old : g₀∈old) (g₁old : g₁∈old)
    (pastLeft : neverCenter past (P.image g₀)) (pastRight : neverCenter past (P.image g₁))
    (centers : List (Fin T.order)) (cap : Fin T.order→Nat)
    (seed : List (Payment T w)) (forced : List (Fin T.order×Fin w))
    (bad tests : List (Test (Fin w))) (cover : List (Fin w))
    (literalSeed : seed.map (fun u => (u.1.1,u.2))=
      forced++bad.flatMap (badTarget (A:=debitForest B paid) P g₀ g₁))
    (centerND : centers.Nodup) (centerOld : centers⊆old)
    (supply : ∀ u∈centers,cap u≤(freeTips T old u).length)
    (oneCap : ∀ u,cap u≤q/1000)
    (seedStock : ∀ u∈seed,u.1∈siteTickets T old cap u.1.1)
    (seedOK : ∀ u∈seed,legalSpoke (A:=debitForest B paid) P u)
    (seedUnique : (seed.map Prod.fst).Nodup)
    (room : seed.length+(tests.flatMap Test.heads).length≤q)
    (headUnique : (seed.map Prod.snd++tests.flatMap Test.heads).Nodup)
    (fresh : ∀ y∈tests.flatMap Test.heads,y∉old.map P.image)
    (rich : ∀ s∈tests,3*q≤mass centers
      (fun u => if (∀ y∈s.heads,(debitForest B paid).Adj (P.image u) y) then cap u else 0))
    (covers : cover⊆(seed.map Prod.snd++tests.flatMap Test.heads)++
      seed.map (fun u => P.image u.1.1))
    (included : (debitForest B paid).edges⊆H.edges)
    (pairPartition : ∀ p∈future,p.1≠p.2 ∧ (Test.pair p.1 p.2∈bad ∨ Test.pair p.1 p.2∈tests))
    (coolSeed : ∀ u∈seed,outDegree past (P.image u.1.1)<q/3)
    (coolCenter : ∀ u∈centers,outDegree past (P.image u)<q/3)
    (quietSeed : ∀ u∈seed,∀ p∈future,P.image u.1.1≠p.1 ∧ P.image u.1.1≠p.2)
    (quietCenter : ∀ u∈centers,∀ p∈future,P.image u≠p.1 ∧ P.image u≠p.2) :
    ∃ F : DirectedSystem w,∃ loop : noLoops F,∃ extra,
      ∃ Q : PartialEmbedding T.graph H (old++extra),
        GuardRun future (past++F) q (r+1) ∧
        (orientedDebit F loop).Nodup ∧ orientedDebit F loop⊆(debitForest B paid).edges ∧
        (orientedDebit F loop).length≤q ∧
        (∀ x∈cover,∃ e∈orientedDebit F loop,endpoint e x) ∧
        ∀ x∈old,Q.image x=P.image x := by
  obtain ⟨F,nl,extra,out,G,nd,live,size,hits,keep,_⟩ :=
    pay_system_replay_original P paid past pastNL pastKnown q r future state g₀ g₁ guards
      g₀old g₁old pastLeft pastRight centers cap seed forced bad tests cover literalSeed
      centerND centerOld supply oneCap seedStock seedOK seedUnique room headUnique fresh
      rich covers included pairPartition coolSeed coolCenter quietSeed quietCenter
  exact ⟨F,nl,extra,out,G,nd,live,size,hits,keep⟩

end BHPT.SmallCore.Assisted
