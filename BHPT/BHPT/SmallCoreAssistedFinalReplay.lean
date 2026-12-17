module
public import BHPT.SmallCoreAssistedReplaySeed
public import BHPT.SmallCoreAssistedFinish

@[expose] public section

namespace BHPT.SmallCore.Assisted
variable {T : Tree} {H : Graph w} {old : List (Fin T.order)}
variable (P : PartialEmbedding T.graph H old)

open Classical in
/-- Actual §3.2 rejoin: from the native chosen core and compatible site
capacities, construct the ordered seed, actual original leaf extensions,
and the concrete oriented payment whose next guard state is certified. -/
theorem pay_assisted_replay_original
    (B : Graph w) (paid : List (Edge w)) (past : DirectedSystem w) (pastNL : noLoops past)
    (pastKnown : orientedDebit past pastNL⊆paid)
    (q run : Nat) (future : List (Fin w×Fin w)) (state : GuardRun future past q run)
    (g₀ g₁ : Fin T.order) (different : g₀≠g₁) (g₀old : g₀∈old) (g₁old : g₁∈old)
    (pastLeft : neverCenter past (P.image g₀)) (pastRight : neverCenter past (P.image g₁))
    (bad : List (Test (Fin w))) (single : List (Fin w)) (paired : List (Test (Fin w)))
    (C : List (Fin T.order)) (Cnd : C.Nodup) (Csub : C⊆old)
    (centers : List (Fin T.order)) (centerND : centers.Nodup) (centerOld : centers⊆old)
    (offer : Fin T.order→List (Fin w))
    (offND : ∀ u∈C,(offer u).Nodup) (offSub : ∀ u∈C,offer u⊆single)
    (room : ∀ u∈C,C.length+(bad.flatMap Test.heads).length≤(offer u).length)
    (edge : ∀ u∈C,∀ y∈offer u,(debitForest B paid).Adj (P.image u) y)
    (noOld : ∀ y∈(bad.flatMap Test.heads++single)++paired.flatMap Test.heads,
      y∉old.map P.image)
    (distinctHeads : ((bad.flatMap Test.heads++single)++paired.flatMap Test.heads).Nodup)
    (qroom : ((bad.flatMap Test.heads++single)++paired.flatMap Test.heads).length≤q)
    (cover : List (Fin w))
    (coverSpec : cover⊆((bad.flatMap Test.heads++single)++paired.flatMap Test.heads)++C.map P.image)
    (safe : ∀ s∈bad,match s with
      | .single y => (debitForest B paid).Adj (P.image g₀) y ∨ (debitForest B paid).Adj (P.image g₁) y
      | .pair y z => (debitForest B paid).Adj (P.image g₀) y ∧ (debitForest B paid).Adj (P.image g₁) z)
    (cap : Fin T.order→Nat)
    (seedStock : ∀ u,(if u=g₀ ∨ u=g₁ then bad.length else 0)+(if u∈C then 1 else 0)≤
      (siteTickets T old cap u).length)
    (supply : ∀ u∈centers,cap u≤(freeTips T old u).length)
    (oneCap : ∀ u,cap u≤q/1000)
    (rich : ∀ s∈single.map Test.single++paired,3*q≤mass centers
      (fun u => if (∀ y∈s.heads,(debitForest B paid).Adj (P.image u) y) then cap u else 0))
    (included : (debitForest B paid).edges⊆H.edges)
    (pairs : ∀ p∈future,p.1≠p.2 ∧ (Test.pair p.1 p.2∈bad ∨ Test.pair p.1 p.2∈paired))
    (coolC : ∀ u∈C,outDegree past (P.image u)<q/3)
    (coolG : ∀ u,u=g₀ ∨ u=g₁→outDegree past (P.image u)<q/3)
    (coolCenter : ∀ u∈centers,outDegree past (P.image u)<q/3)
    (quietC : ∀ u∈C,∀ p∈future,P.image u≠p.1 ∧ P.image u≠p.2)
    (quietG : ∀ u,u=g₀ ∨ u=g₁→∀ p∈future,P.image u≠p.1 ∧ P.image u≠p.2)
    (quietCenter : ∀ u∈centers,∀ p∈future,P.image u≠p.1 ∧ P.image u≠p.2) :
    ∃ F : DirectedSystem w,∃ loop : noLoops F,∃ extra,
      ∃ Q : PartialEmbedding T.graph H (old++extra),
        GuardRun future (past++F) q (run+1) ∧
        (orientedDebit F loop).Nodup ∧ orientedDebit F loop⊆(debitForest B paid).edges ∧
        (orientedDebit F loop).length≤q ∧
        (∀ x∈cover,∃ e∈orientedDebit F loop,endpoint e x) ∧
        (∀ x∈old,Q.image x=P.image x) ∧
        Nonempty (PaidOriginal P F extra Q) := by
  let X := bad.flatMap Test.heads
  let G := paired.flatMap Test.heads
  let heads := (X++single)++G
  have badND : X.Nodup := (List.nodup_append.mp (List.nodup_append.mp distinctHeads).1).1
  have Snd : single.Nodup := (List.nodup_append.mp (List.nodup_append.mp distinctHeads).1).2.1
  obtain ⟨seed,Fd,fOwners,literal,fHeads,ndH,ndT,seedOK,actual,span⟩ :=
    build_replay_seed (A:=debitForest B paid) P g₀ g₁ different g₀old g₁old bad C Cnd Csub offer offND room edge
      (fun u um y ym => noOld y (List.mem_append_left _ (List.mem_append_right _ (offSub u um ym))))
      (fun y ym => noOld y (List.mem_append_left _ (List.mem_append_left _ ym))) badND safe cap seedStock
  let used := Fd.map Prod.snd
  let unused := mask single used
  let todo := unused.map Test.single++paired
  have fSub : used⊆single := by
    intro y ym
    obtain ⟨u,uo,rfl⟩ := List.mem_map.mp ym
    have m : u.1∈C := fOwners ▸ List.mem_map.mpr ⟨u,uo,rfl⟩
    exact offSub u.1 m (actual u uo)
  have fnd : used.Nodup := by
    rw [fHeads] at ndH
    exact (List.nodup_append.mp ndH).1
  have permU := remove_used_perm Snd fnd fSub
  have todoHeads : todo.flatMap Test.heads=unused++G := by
    simp [todo,G,only_head]
  have hPerm : (seed.map Prod.snd++todo.flatMap Test.heads).Perm heads := by
    rw [fHeads,todoHeads]
    have rearrange := (List.perm_append_comm (l₁:=used) (l₂:=X)).append_right (unused++G)
    have rhs := (permU.append_left X).append_right G
    exact rearrange.trans (by simpa only [heads,List.append_assoc] using rhs)
  have ndAll := hPerm.nodup_iff.mpr distinctHeads
  have capAll := hPerm.length_eq
  rw [List.length_append,List.length_map] at capAll
  have roomAll : seed.length+(todo.flatMap Test.heads).length≤q := by
    change heads.length≤q at qroom
    omega
  have todoSub : todo⊆single.map Test.single++paired := by
    intro s sm
    rcases List.mem_append.mp sm with ts|ps
    · obtain ⟨y,ym,rfl⟩ := List.mem_map.mp ts
      exact List.mem_append_left _ (List.mem_map.mpr ⟨y,(mem_mask.mp ym).1,rfl⟩)
    · exact List.mem_append_right _ ps
  have fresh : ∀ y∈todo.flatMap Test.heads,y∉old.map P.image := by
    intro y ym
    exact noOld y (hPerm.mem_iff.mp (List.mem_append_right _ ym))
  have finalCover : cover⊆(seed.map Prod.snd++todo.flatMap Test.heads)++
      seed.map (fun r => P.image r.1.1) := by
    intro y ym
    rcases List.mem_append.mp (coverSpec ym) with inH|inC
    · exact List.mem_append_left _ (hPerm.mem_iff.mpr inH)
    · exact List.mem_append_right _ (span inC)
  have seedClass (u : Payment T w) (um : u∈seed) : u.1.1∈C ∨ u.1.1=g₀ ∨ u.1.1=g₁ := by
    have inL : (u.1.1,u.2)∈Fd++bad.flatMap (badTarget (A:=debitForest B paid) P g₀ g₁) :=
      literal ▸ List.mem_map.mpr ⟨u,um,rfl⟩
    rcases List.mem_append.mp inL with regular|guard
    · exact .inl (fOwners ▸ List.mem_map.mpr ⟨_,regular,rfl⟩)
    · obtain ⟨s,sm,sr⟩ := List.mem_flatMap.mp guard
      exact .inr (bad_target_each (A:=debitForest B paid) P g₀ g₁ s (safe s sm) _ sr).1
  exact pay_system_replay_original P paid past pastNL pastKnown q run future state
    g₀ g₁ different g₀old g₁old pastLeft pastRight centers cap seed Fd bad todo cover literal
    centerND centerOld supply oneCap (fun u um => (seedOK u um).1) (fun u um => (seedOK u um).2)
    ndT roomAll ndAll fresh (fun t tm => rich t (todoSub tm)) finalCover included
    (fun p pm => ⟨(pairs p pm).1,(pairs p pm).2.imp id (List.mem_append_right _)⟩)
    (fun u um => (seedClass u um).elim (coolC u.1.1) (coolG u.1.1)) coolCenter
    (fun u um => (seedClass u um).elim (quietC u.1.1) (quietG u.1.1)) quietCenter

open Classical in
/-- Compatibility entry point for callers that only need the physical debit. -/
theorem pay_assisted_replay
    (B : Graph w) (paid : List (Edge w)) (past : DirectedSystem w) (pastNL : noLoops past)
    (pastKnown : orientedDebit past pastNL⊆paid)
    (q run : Nat) (future : List (Fin w×Fin w)) (state : GuardRun future past q run)
    (g₀ g₁ : Fin T.order) (different : g₀≠g₁) (g₀old : g₀∈old) (g₁old : g₁∈old)
    (pastLeft : neverCenter past (P.image g₀)) (pastRight : neverCenter past (P.image g₁))
    (bad : List (Test (Fin w))) (single : List (Fin w)) (paired : List (Test (Fin w)))
    (C : List (Fin T.order)) (Cnd : C.Nodup) (Csub : C⊆old)
    (centers : List (Fin T.order)) (centerND : centers.Nodup) (centerOld : centers⊆old)
    (offer : Fin T.order→List (Fin w))
    (offND : ∀ u∈C,(offer u).Nodup) (offSub : ∀ u∈C,offer u⊆single)
    (room : ∀ u∈C,C.length+(bad.flatMap Test.heads).length≤(offer u).length)
    (edge : ∀ u∈C,∀ y∈offer u,(debitForest B paid).Adj (P.image u) y)
    (noOld : ∀ y∈(bad.flatMap Test.heads++single)++paired.flatMap Test.heads,
      y∉old.map P.image)
    (distinctHeads : ((bad.flatMap Test.heads++single)++paired.flatMap Test.heads).Nodup)
    (qroom : ((bad.flatMap Test.heads++single)++paired.flatMap Test.heads).length≤q)
    (cover : List (Fin w))
    (coverSpec : cover⊆((bad.flatMap Test.heads++single)++paired.flatMap Test.heads)++C.map P.image)
    (safe : ∀ s∈bad,match s with
      | .single y => (debitForest B paid).Adj (P.image g₀) y ∨ (debitForest B paid).Adj (P.image g₁) y
      | .pair y z => (debitForest B paid).Adj (P.image g₀) y ∧ (debitForest B paid).Adj (P.image g₁) z)
    (cap : Fin T.order→Nat)
    (seedStock : ∀ u,(if u=g₀ ∨ u=g₁ then bad.length else 0)+(if u∈C then 1 else 0)≤
      (siteTickets T old cap u).length)
    (supply : ∀ u∈centers,cap u≤(freeTips T old u).length)
    (oneCap : ∀ u,cap u≤q/1000)
    (rich : ∀ s∈single.map Test.single++paired,3*q≤mass centers
      (fun u => if (∀ y∈s.heads,(debitForest B paid).Adj (P.image u) y) then cap u else 0))
    (included : (debitForest B paid).edges⊆H.edges)
    (pairs : ∀ p∈future,p.1≠p.2 ∧ (Test.pair p.1 p.2∈bad ∨ Test.pair p.1 p.2∈paired))
    (coolC : ∀ u∈C,outDegree past (P.image u)<q/3)
    (coolG : ∀ u,u=g₀ ∨ u=g₁→outDegree past (P.image u)<q/3)
    (coolCenter : ∀ u∈centers,outDegree past (P.image u)<q/3)
    (quietC : ∀ u∈C,∀ p∈future,P.image u≠p.1 ∧ P.image u≠p.2)
    (quietG : ∀ u,u=g₀ ∨ u=g₁→∀ p∈future,P.image u≠p.1 ∧ P.image u≠p.2)
    (quietCenter : ∀ u∈centers,∀ p∈future,P.image u≠p.1 ∧ P.image u≠p.2) :
    ∃ F : DirectedSystem w,∃ loop : noLoops F,∃ extra,
      ∃ Q : PartialEmbedding T.graph H (old++extra),
        GuardRun future (past++F) q (run+1) ∧
        (orientedDebit F loop).Nodup ∧ orientedDebit F loop⊆(debitForest B paid).edges ∧
        (orientedDebit F loop).length≤q ∧
        (∀ x∈cover,∃ e∈orientedDebit F loop,endpoint e x) ∧
        ∀ x∈old,Q.image x=P.image x := by
  obtain ⟨F,nl,extra,out,G,nd,live,size,hits,keep,_⟩ :=
    pay_assisted_replay_original P B paid past pastNL pastKnown q run future state g₀ g₁
      different g₀old g₁old pastLeft pastRight bad single paired C Cnd Csub centers centerND
      centerOld offer offND offSub room edge noOld distinctHeads qroom cover coverSpec safe cap
      seedStock supply oneCap rich included pairs coolC coolG coolCenter quietC quietG quietCenter
  exact ⟨F,nl,extra,out,G,nd,live,size,hits,keep⟩

end BHPT.SmallCore.Assisted
