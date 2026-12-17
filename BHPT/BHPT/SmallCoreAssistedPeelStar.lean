module
public import BHPT.SmallCoreAssistedRealize

@[expose] public section

namespace BHPT.SmallCore.Assisted

def peelAnchor (T : Tree) (u : Fin T.order) (x : Fin w) :
    PartialEmbedding T.graph (Edge.graphComplete w) [u] where
  image := fun _ => x
  injectiveOn := fun a b _ => (List.eq_of_mem_singleton a).trans (List.eq_of_mem_singleton b).symm
  adjacent := by
    intro a b ha hb h
    rw [List.eq_of_mem_singleton ha,List.eq_of_mem_singleton hb] at h
    exact False.elim ((T.graph.adj_irrefl _) h)

structure PeelStar (T : Tree) (x : Fin w) (heads : List (Fin w)) where
  root : Fin T.order
  tips : List (Fin T.order)
  embed : PartialEmbedding T.graph (Edge.graphComplete w) (root::tips)
  placed : embed.image root=x
  stock : (withheldLeaves T.graph root).length ≥ heads.length
  tipsNodup : tips.Nodup
  original : tips⊆withheldLeaves T.graph root
  assignment : tips.map embed.image=heads
  paid : List (Edge w)
  distinct : paid.Nodup
  edgeCount : paid.length=heads.length
  atOwner : ∀ e∈paid,endpoint e x ∧ ∃ y∈heads,endpoint e y
  paidHead : ∀ y∈heads,∃ e∈paid,endpoint e x ∧ endpoint e y

theorem realizePeelStar (T : Tree) (u : Fin T.order) (x : Fin w) (heads : List (Fin w))
    (hn : heads.Nodup) (outside : x∉heads)
    (room : heads.length≤(withheldLeaves T.graph u).length) :
    ∃ S : PeelStar T x heads,S.root=u := by
  let K := Edge.graphComplete w
  let P := peelAnchor T u x
  let ts := (withheldLeaves T.graph u).take heads.length
  have len : ts.length=heads.length := by simp [ts,Nat.min_eq_left room]
  let L : List (Payment T w) := (ts.zip heads).map (fun a => ((u,a.1),a.2))
  have orig : L.map (fun a => a.1.2)=ts := by
    simp only [L,List.map_map]; exact List.map_fst_zip (by omega)
  have tgt : L.map Prod.snd=heads := by
    simp only [L,List.map_map]; exact List.map_snd_zip (by omega)
  have fixed : ∀ a∈L,a.1.1=u := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    rfl
  have ok : ∀ a∈L,legalSpoke (A:=K) P a := by
    intro a ha
    have hm : a.1.2∈ts := orig ▸ List.mem_map.mpr ⟨a,ha,rfl⟩
    have hit : a.1.2∈withheldLeaves T.graph u := List.mem_of_mem_take hm
    have head : a.2∈heads := tgt ▸ List.mem_map.mpr ⟨a,ha,rfl⟩
    refine ⟨by simp [fixed a ha],by simpa [fixed a ha] using hit,?_,by simpa [P,peelAnchor] using
      (fun eq : a.2=x => outside (eq ▸ head)),Graph.adj_complete.mpr (fun eq => by change x=a.2 at eq; exact outside (eq ▸ head))⟩
    intro h
    have same := List.eq_of_mem_singleton h
    have a := (withheld_degree _ _ _ hit).2
    rw [same] at a
    exact T.graph.adj_irrefl _ a
  have nd : ts.Nodup := (withheld_distinct T.graph u).take
  obtain ⟨Q,keep,arrive,hPay⟩ := realize P L ok (orig ▸ nd) (tgt ▸ hn) (fun _ h => h)
  let D := L.attach.map (fun a => paidEdge P ⟨a.val,ok a.val a.property⟩)
  obtain ⟨distinct,_,edgeCount,_⟩ := hPay
  have rootAt : Q.image u=x := keep _ List.mem_cons_self
  have supported : ∀ e∈D,endpoint e x ∧ ∃ y∈heads,endpoint e y := by
    intro e he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    have h := paid_endpoints (A:=K) P ⟨a.val,ok a.val a.property⟩
    exact ⟨h.1,a.val.2,tgt ▸ List.mem_map.mpr ⟨a.val,a.property,rfl⟩,h.2⟩
  have exactHd : ∀ y∈heads,∃ e∈D,endpoint e x ∧ endpoint e y := by
    intro y hy
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp (tgt.symm ▸ hy)
    let b : {a // a∈L} := ⟨a,ha⟩
    let c : {a : Payment T w // legalSpoke (A:=K) P a} := ⟨a,ok a ha⟩
    have h := paid_endpoints P c
    exact ⟨paidEdge P c,List.mem_map.mpr ⟨b,List.mem_attach _ _,rfl⟩,h.1,eq ▸ h.2⟩
  have tipsEq : (L.map (fun a => a.1.2)).map Q.image=heads := by
    rw [←tgt,List.map_map]
    exact List.map_congr_left (fun a ha => arrive a ha)
  have count : D.length=heads.length := by
    change D.length=L.length at edgeCount
    rw [edgeCount,←List.length_map (as:=L) Prod.snd,tgt]
  let Q' : PartialEmbedding T.graph (Edge.graphComplete w) (u::ts) := orig ▸ Q
  have m : Q'.image=Q.image := by
    generalize List.map (fun a => a.1.2) L = A at orig Q Q'
    cases orig
    rfl
  exact ⟨⟨u,ts,Q',by rw [m]; exact rootAt,room,nd,
    fun t h => List.mem_of_mem_take h,by rw [m]; simpa only [orig] using tipsEq,
    D,distinct,count,supported,exactHd⟩,rfl⟩

end BHPT.SmallCore.Assisted
