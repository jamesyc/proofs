module
public import BHPT.SmallCoreAssistedClosedPaymentFacts

@[expose] public section

namespace BHPT.SmallCore.Assisted
open Classical
open DiffuseOwner

private theorem test_heads_bound (L : List (Test α)) : (L.flatMap Test.heads).length≤2*L.length := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    cases t <;> simp only [Test.heads,List.length_cons,List.length_nil] <;> omega

private theorem rat_bad_budget {L c : Nat} (lt : (c:Rat)<(L:Rat)/10) : 10*c<L := by
  have h := (Rat.lt_div_iff' (by decide : (0:Rat)<10)).mp lt
  apply Rat.natCast_lt_natCast.mp
  have ten : ((10:Nat):Rat)=10 := rfl
  simpa only [Rat.natCast_mul,ten] using h

namespace ClosedSource
variable {T : Tree} {q K n b : Nat} (U : ClosedSource T q K n b)

/-- Finalize one actual reached stage. Derive the whole-panel target
roster, original leaf supply, good offers, bad fallbacks and quiet
future guards from the one original source and the actual prior ledger. -/
theorem pay_guard_panel_original {Q : List (Fin w)} {E : List (Edge w)} {live outside : List (Fin T.order)}
    (f : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) live)
    (loc : (U.g₀::U.g₁::U.centers)⊆live)
    (outND : outside.Nodup) (outLen : outside.length≤1)
    (outLoc : outside⊆live)
    (outAway : ∀ u∈outside,f.image u∉Q)
    (outWeight : ∀ u∈outside,K≤tipCount T u)
    (subCore : live⊆T.coreLabels)
    (past : DirectedSystem w) (nl : noLoops past) (a c : Fin w)
    (future : List (Fin w×Fin w)) (r : Nat)
    (state : GuardRun ((a,c)::future) past q r)
    (qa : a∈Q) (qc : c∈Q) (fa : f.image U.g₀=a) (fc : f.image U.g₁=c)
    (hq : ∀ u∈U.centers,f.image u∈Q)
    (exactOcc : ∀ y∈Q,y∈live.map f.image ↔ y∈(U.g₀::U.g₁::U.centers).map f.image)
    (pairsND : (pairHeads ((a,c)::future)).Nodup)
    (pairsInside : pairHeads future⊆Q)
    (reserved : ∀ u∈U.centers,f.image u∉pairHeads future)
    (cool : ∀ u∈U.centers,outDegree past (f.image u)<q/3)
    (outCool : ∀ u∈outside,outDegree past (f.image u)<q/3)
    (Qnd : Q.Nodup) (qlen : Q.length=q) (scale : 9*(r+future.length)≤q)
    (big : 1000000≤q) (Klarge : 3000000000≤K)
    (cliqueFresh : ∀ e∈E,e∉(cliqueZone (Q++outside.map f.image)).edges)
    (fav :
      let score (t : Test (Fin w)) := mass U.centers
        (fun u => if (∀ y∈t.heads,(debitForest (Edge.graphComplete w) (orientedDebit past nl)).Adj
                          (f.image u) y) then U.cap u else 0)
      (((testsAt Q [] future).filter (fun t => decide (score t<3*q))).length:Rat)<
        (U.cap U.g₁:Rat)/10) :
    ∃ F : DirectedSystem w,∃ loop : noLoops F,∃ extra,
      ∃ out : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E)
              (live++extra),
        GuardRun future (past++F) q (r+1) ∧
        (orientedDebit F loop).Nodup ∧
        orientedDebit F loop⊆(debitForest (cliqueZone (Q++outside.map f.image)) (orientedDebit past nl)).edges ∧
        (orientedDebit F loop).length≤q ∧
        (∀ x∈Q++outside.map f.image,∃ e∈orientedDebit F loop,endpoint e x) ∧
        (∀ u∈live,out.image u=f.image u) ∧
        Nonempty (PaidOriginal f F extra out) := by
  let B := cliqueZone (Q++outside.map f.image)
  let paid := orientedDebit past nl
  let C₀ := U.g₀::U.g₁::U.centers
  let C := C₀++outside
  let occ := C₀.map f.image
  let score (t : Test (Fin w)) := mass U.centers
    (fun u => if ∀ y∈t.heads,(debitForest (Edge.graphComplete w) paid).Adj (f.image u) y then U.cap u else 0)
  let bad (t : Test (Fin w)) := decide (score t<3*q)
  let X := badProbes Q occ future bad
  let S := goodSingles Q occ future bad
  let J := goodPairs future bad
  let H := (X.flatMap Test.heads++S)++J.flatMap Test.heads
  let offer (u : Fin T.order) := cleanOffers B paid Q occ (X.flatMap Test.heads) future (f.image u)
  have nC₀ : C₀.Nodup := U.sites_nodup
  have g₀m : U.g₀∈C₀ := List.mem_cons_self
  have g₁m : U.g₁∈C₀ := List.mem_cons_of_mem _ List.mem_cons_self
  have ge : U.g₀≠U.g₁ := fun e => (List.nodup_cons.mp nC₀).1 (List.mem_cons.mpr (.inl e))
  have ym (u : Fin T.order) (h : u∈C₀) : f.image u∈Q := by
    rcases List.mem_cons.mp h with e|h
    · subst u; rwa [fa]
    · rcases List.mem_cons.mp h with e|h
      · subst u; rwa [fc]
      · exact hq u h
  have nC : C.Nodup := List.nodup_append.mpr ⟨nC₀,outND,
    fun u um v vm eq => outAway v vm (eq ▸ ym u um)⟩
  have CO : C⊆live := fun _ h => (List.mem_append.mp h).elim (loc ·) (outLoc ·)
  have locAll (u : Fin T.order) (h : u∈C) : f.image u∈Q++outside.map f.image :=
    (List.mem_append.mp h).elim (fun t => List.mem_append_left _ (ym u t))
      (fun t => List.mem_append_right _ (List.mem_map.mpr ⟨u,t,rfl⟩))
  have pND := (List.nodup_cons.mp (List.nodup_cons.mp pairsND).2).2
  have noA : a∉pairHeads future := fun h => (List.nodup_cons.mp pairsND).1 (List.mem_cons_of_mem _ h)
  have noC : c∉pairHeads future := (List.nodup_cons.mp (List.nodup_cons.mp pairsND).2).1
  have quietAll (u : Fin T.order) (h : u∈C₀) : f.image u∉pairHeads future := by
    rcases List.mem_cons.mp h with e|h
    · subst u; rwa [fa]
    · rcases List.mem_cons.mp h with e|h
      · subst u; rwa [fc]
      · exact reserved u h
  have free (x : Fin w) (hx : x∈pairHeads future) : x∉occ := by
    intro hm
    obtain ⟨u,um,eq⟩ := List.mem_map.mp hm
    exact quietAll u um (eq ▸ hx)
  obtain ⟨hdND,hdLen,hdSub,hdFree,hdCover⟩ :=
    closed_test_heads (Q:=Q) (occupied:=occ) Qnd pND pairsInside free bad
  have hdND : H.Nodup := by simpa only [H,List.append_assoc] using hdND
  have hdLen : H.length≤q := by simpa only [H,List.append_assoc,qlen] using hdLen
  have hdSub : H⊆Q := by simpa only [H,List.append_assoc] using hdSub
  have hdFree : ∀ y∈H,y∉occ := by simpa only [H,List.append_assoc] using hdFree
  have hdCover : ∀ y∈Q,y∈occ∨y∈H := by simpa only [H,List.append_assoc] using hdCover
  have complete (x : Fin w) : x∈Q++outside.map f.image→x∈H++C.map f.image := by
    intro h
    rw [show C=C₀++outside from rfl,List.map_append]
    rcases List.mem_append.mp h with q|out
    · exact (hdCover x q).elim (fun a => List.mem_append_right _ (List.mem_append_left _ a)) (List.mem_append_left _)
    · exact List.mem_append_right _ (List.mem_append_right _ out)
  have pastG := state.never (a,c) List.mem_cons_self
  have pastD := state.split (a,c) List.mem_cons_self
  have tail (p : Fin w×Fin w) (hp : p∈future) :
      neverCenter past p.1 ∧ neverCenter past p.2 :=
    state.never p (List.mem_cons_of_mem _ hp)
  have state' : GuardRun future past q r :=
    ⟨tail,fun p hp => state.split p (List.mem_cons_of_mem _ hp),state.outgoing,state.incoming,state.mass⟩
  have smallBad : 10*X.length<U.cap U.g₁ := by
    have z : ((badProbes Q [] future bad).length:Rat)<(U.cap U.g₁:Rat)/10 := fav
    have h := rat_bad_budget z
    have le := bad_probe_count Q occ future bad
    change X.length≤_ at le
    omega
  have capTop (u : Fin T.order) : U.cap u≤q/1000 := Nat.min_le_right _ _
  have boundC : 1000*C₀.length≤q := by
    have a₀ := Nat.mul_le_mul_right C₀.length Klarge
    have b₀ : K*C₀.length≤3000000*q := U.count
    omega
  have clen : C.length=occ.length+outside.length := by simp [C,occ]
  have occSmall : 1000*occ.length≤q := by simpa [occ] using boundC
  have badCap := capTop U.g₁
  have targetsSmall : (X.flatMap Test.heads).length≤2*X.length := test_heads_bound _
  have deg := (guard_physical_degrees state nl).1
  have rich (s : Test (Fin w)) (hs : s∈S.map Test.single++J) :
      3*q≤mass U.centers (fun u => if ∀ y∈s.heads,(debitForest B paid).Adj (f.image u) y then U.cap u else 0) := by
    have h : 3*q≤score s := good_single_rich score hs
    have headIn : s.heads⊆Q := by
      intro y hy
      apply hdSub
      rcases List.mem_append.mp hs with z|z
      · obtain ⟨x,xm,rfl⟩ := List.mem_map.mp z
        have eq : y=x := List.eq_of_mem_singleton hy
        exact List.mem_append_left _ (List.mem_append_right _ (eq.symm ▸ xm))
      · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s,z,hy⟩)
    have z : mass U.centers (fun u => if ∀ y∈s.heads,(debitForest B paid).Adj (f.image u) y
        then U.cap u else 0)=score s := by
      unfold mass score
      congr 1
      apply List.map_congr_left
      intro u um
      have fact : (∀ y∈s.heads,(debitForest B paid).Adj (f.image u) y) ↔
          ∀ y∈s.heads,(debitForest (Edge.graphComplete w) paid).Adj (f.image u) y :=
        ⟨fun h y hy => (debited_clique_adj (List.mem_append_left _ (hq u um)) (List.mem_append_left _ (headIn hy))).mp (h y hy),
         fun h y hy => (debited_clique_adj (List.mem_append_left _ (hq u um)) (List.mem_append_left _ (headIn hy))).mpr (h y hy)⟩
      simp only [fact]
    exact z.symm ▸ h
  have stays (e : Edge w) (em : e∈(debitForest B paid).edges) :
      e∈(debitForest (Edge.graphComplete w) E).edges :=
    mem_debitForest.mpr ⟨Edge.mem_complete e,fun hm => cliqueFresh e hm (mem_debitForest.mp em).1⟩
  have offerND (u : Fin T.order) : (offer u).Nodup :=
    (maskForest_nodup (maskForest_nodup Qnd)).filter _
  have offerSub (u : Fin T.order) : offer u⊆S := by
    intro y hy
    obtain ⟨ys,hb⟩ := mem_maskForest.mp (List.mem_filter.mp hy).1
    refine List.mem_filter.mpr ⟨ys,?_⟩
    by_cases bp : bad (.single y)=true
    · exact False.elim (hb (List.mem_flatMap.mpr ⟨.single y,
        List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map.mpr ⟨y,ys,rfl⟩),bp⟩,
        List.mem_cons_self⟩))
    · simp [bp]
  have fromOffer (u : Fin T.order) (y : Fin w) (hy : y∈offer u) :
      (debitForest B paid).Adj (f.image u) y := by
    have a := (List.mem_filter.mp hy).2
    exact of_decide_eq_true a
  have choices (u : Fin T.order) (um : u∈C) :
      C.length+(X.flatMap Test.heads).length≤(offer u).length := by
    have all (y : Fin w) (hy : y∈Q) (ne : f.image u≠y) : B.Adj (f.image u) y := by
      obtain ⟨e,em,h⟩ := Graph.adj_complete.mpr ne
      refine ⟨e,(Graph.mem_induce _ _ _).mpr ⟨em,?_,?_⟩,h⟩
      · rcases h with m|m
        · exact m.1.symm ▸ locAll u um
        · exact m.2.symm ▸ List.mem_append_left _ hy
      · rcases h with m|m
        · exact m.2.symm ▸ List.mem_append_left _ hy
        · exact m.1.symm ▸ locAll u um
    have h := clean_offers_count B paid Q occ (X.flatMap Test.heads) future (f.image u) Qnd all
    change Q.length≤(offer u).length+occ.length+2*future.length+
      (X.flatMap Test.heads).length+(debitTargets paid (f.image u)).length+1 at h
    rw [qlen] at h
    have gd := deg (f.image u)
    change (debitTargets paid (f.image u)).length≤q/3+q/1000+r at gd
    omega
  have hnOld (y : Fin w) (hy : y∈H) :
      y∉(live).map f.image := by
    intro e
    exact hdFree y hy ((exactOcc y (hdSub hy)).mp e)
  have guardQuiet (u : Fin T.order) (hu : u=U.g₀ ∨ u=U.g₁) : neverCenter past (f.image u) := by
    rcases hu with rfl|rfl
    · rw [fa]; exact pastG.1
    · rw [fc]; exact pastG.2
  have pastPair (s : Test (Fin w)) : s∈X →
      match s with
      | .single y => (debitForest B paid).Adj (f.image U.g₀) y ∨ (debitForest B paid).Adj (f.image U.g₁) y
      | .pair y z => (debitForest B paid).Adj (f.image U.g₀) y ∧ (debitForest B paid).Adj (f.image U.g₁) z := by
    intro ss
    have member (y : Fin w) (h : y∈s.heads) : y∈H :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨s,ss,h⟩))
    have ne (u : Fin T.order) (um : u∈C₀) (y : Fin w) (hy : y∈s.heads) :
        f.image u≠y := fun e => hdFree y (member y hy) (List.mem_map.mpr ⟨u,um,e⟩)
    cases s with
    | single y =>
      rw [fa,fc]
      rcases guard_fallback pastD (x:=y) with h|h
      · exact .inl (now_available nl (List.mem_append_left _ qa) (List.mem_append_left _ (hdSub (member y List.mem_cons_self)))
          (fa ▸ ne _ g₀m _ List.mem_cons_self) h)
      · exact .inr (now_available nl (List.mem_append_left _ qc) (List.mem_append_left _ (hdSub (member y List.mem_cons_self)))
          (fc ▸ ne _ g₁m _ List.mem_cons_self) h)
    | pair y z =>
      have t := (List.mem_filter.mp ss).1
      rcases List.mem_append.mp t with s|s
      · obtain ⟨p,_,eq⟩ := List.mem_map.mp s
        cases eq
      · obtain ⟨p,hp,eq⟩ := List.mem_map.mp s
        simp only [Test.pair.injEq] at eq
        have py := eq.1 ▸ (tail p hp).1
        have pz := eq.2 ▸ (tail p hp).2
        rw [fa,fc]
        exact ⟨now_available nl (List.mem_append_left _ qa) (List.mem_append_left _ (hdSub (member y List.mem_cons_self)))
            (fa ▸ ne _ g₀m _ List.mem_cons_self) (never_center_nonadjacent pastG.1 py),
          now_available nl (List.mem_append_left _ qc) (List.mem_append_left _ (hdSub (member z (List.mem_cons_of_mem _ List.mem_cons_self))))
            (fc ▸ ne _ g₁m _ (List.mem_cons_of_mem _ List.mem_cons_self))
            (never_center_nonadjacent pastG.2 pz)⟩
  have sup (u : Fin T.order) : U.cap u≤(freeTips T (live) u).length := by
    have full : freeTips T live u=withheldLeaves T.graph u := by
      unfold freeTips
      apply List.filter_eq_self.mpr
      intro y hy
      have lo := (withheld_degree _ _ _ hy).1
      by_cases seen : y∈live
      · have hi := (T.mem_coreLabels y).mp (subCore seen)
        omega
      · simp [seen]
    rw [full]
    exact Nat.min_le_left _ _
  have seedStock (u : Fin T.order) :
      (if u=U.g₀ ∨ u=U.g₁ then X.length else 0)+(if u∈C then 1 else 0)≤
        (siteTickets T (live) U.cap u).length := by
    have eq : (siteTickets T (live) U.cap u).length=U.cap u := by
      simp [siteTickets,Nat.min_eq_left (sup u)]
    rw [eq]
    by_cases g : u=U.g₀∨u=U.g₁
    · have e : U.cap U.g₁≤U.cap u := g.elim (fun h => h.symm ▸ U.guardOrder) (fun h => h.symm ▸ Nat.le_refl _)
      by_cases m : u∈C <;> simp [g,m] <;> omega
    · by_cases m : u∈C
      · have k : K≤tipCount T u := (List.mem_append.mp m).elim
          (fun a => (U.threshold u a).1) (outWeight u)
        have p : 2≤U.cap u := effective_pos (by omega) (by omega) k
        simp [g,m]; omega
      · simp [g,m]
  have classified (p : Fin w×Fin w) (hp : p∈future) :
      p.1≠p.2 ∧ (Test.pair p.1 p.2∈X ∨ Test.pair p.1 p.2∈J) := by
    have nd := (List.pairwise_flatMap.mp pND).1 p hp
    have h : Test.pair p.1 p.2∈pairTests future := List.mem_map.mpr ⟨p,hp,rfl⟩
    refine ⟨fun e => (List.nodup_cons.mp nd).1 (List.mem_singleton.mpr e),?_⟩
    by_cases yes : bad (.pair p.1 p.2)=true
    · exact .inl (List.mem_filter.mpr ⟨List.mem_append_right _ h,yes⟩)
    · exact .inr (List.mem_filter.mpr ⟨h,by simp [yes]⟩)
  have permit (u : Fin T.order) (um : u∈C) (p : Fin w×Fin w) (hp : p∈future) :
      f.image u≠p.1 ∧ f.image u≠p.2 := by
    by_cases inBase : u∈C₀
    · have h := quietAll u inBase
      exact ⟨fun e => h (List.mem_flatMap.mpr ⟨p,hp,List.mem_cons.mpr (.inl e)⟩),
      fun e => h (List.mem_flatMap.mpr ⟨p,hp,List.mem_cons_of_mem _ (List.mem_singleton.mpr e)⟩)⟩
    · have fresh := outAway u ((List.mem_append.mp um).resolve_left inBase)
      exact ⟨fun e => fresh (e.symm ▸ pairsInside (List.mem_flatMap.mpr ⟨p,hp,List.mem_cons_self⟩)),
        fun e => fresh (e.symm ▸ pairsInside (List.mem_flatMap.mpr
          ⟨p,hp,List.mem_cons_of_mem _ List.mem_cons_self⟩))⟩
  have markG (u : Fin T.order) (g : u=U.g₀∨u=U.g₁) : u∈C₀ :=
    g.elim (fun h => h.symm ▸ g₀m) (fun h => h.symm ▸ g₁m)
  have coolG (u : Fin T.order) (g : u=U.g₀∨u=U.g₁) : outDegree past (f.image u)<q/3 := by
    rw [show outDegree past (f.image u)=0 from zero_usage past _ (guardQuiet u g)]
    omega
  have coolC (u : Fin T.order) (um : u∈C) : outDegree past (f.image u)<q/3 := by
    rcases List.mem_append.mp um with base|out
    · rcases List.mem_cons.mp base with h|h
      · exact coolG u (.inl h)
      · rcases List.mem_cons.mp h with h|h
        · exact coolG u (.inr h)
        · exact cool u h
    · exact outCool u out
  exact pay_assisted_replay_original f B paid past nl (fun _ h => h) q r future state'
    U.g₀ U.g₁ ge (loc g₀m) (loc g₁m) (guardQuiet _ (.inl rfl)) (guardQuiet _ (.inr rfl))
    X S J C nC CO U.centers (List.nodup_cons.mp (List.nodup_cons.mp nC₀).2).2
    (fun _ h => loc (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) offer (fun u _ => offerND u)
    (fun u _ => offerSub u) choices (fun u _ y h => fromOffer u y h) hnOld hdND hdLen
    (Q++outside.map f.image) (fun x h => complete x h) pastPair U.cap seedStock (fun u _ => sup u) capTop rich stays classified
    coolC coolG cool permit (fun u g => permit u (List.mem_append_left _ (markG u g)))
    (fun u h => permit u (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))

end ClosedSource
end BHPT.SmallCore.Assisted
