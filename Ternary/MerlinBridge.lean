import Ternary.MerlinPath

/-! The remaining bridge rows cannot come from three sections of the same cover. -/
namespace Ternary.Merlin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit price Five
open Ibis hiding degree
open Wagtail hiding ledger room
open Finch
open Spruce (Ten)
variable {L : List (Box 5)} {s i j k l : Fin 5} {o : Fin 5 → Z}

open Wren (room)

set_option maxHeartbeats 1600000 in
theorem no_bridge (H : Hub L s o) (fr : Zinc.Five s i j k l)
    (p : pairs5 L i j k l s=bridge) (q : Thin (triples5 L i j k l s)) : False := by
  obtain ⟨s',i',j',l',hs,hi,hj,hl,f⟩ := Zinc.remaining (third_first fr)
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,_⟩ := fr
  simp only [pairs5,edgeList,bridge,Spruce.Ten.mk.injEq] at p
  obtain ⟨pij,pik,pil,pis,pjk,pjl,pjs,pkl,pks,pls⟩ := p
  simp only [Thin,triples5,faceList] at q
  obtain ⟨qij,qil,qis,qjl,qjs,qls⟩ := q
  have x := trace_eq L hi hj ik.symm jk.symm ij
  have y := trace_eq L hi hl ik.symm kl il
  have z := trace_eq L hl hs kl sk.symm sl.symm
  have a := (trace_eq L hi hs ik.symm sk.symm si.symm).2
  have b := (trace_eq L hs hj sk.symm jk.symm sj).2
  have c := (trace_eq L hj hl jk.symm kl jl).2
  simp only [Xij_symm L s j,pij,pil,pls,pis,pjs,pjl,
    count12 L k i,count12 L k j,count23 L _ k j,count23 L _ s j,
    qil,qis,qjl,qjs] at x y z a b c
  have e := H.rest k sk.symm
  apply three_letters (Y L k j) (Y L k l) (trace3 L k i' j') (trace3 L k i' l')
    (trace3 L k l' s') (o k)
  · intro w
    have t : C (restrictList L k w) 0=0 := by
      have h := one_cut L k w
      rw [H.noPoints,e] at h; omega
    have r : Xi (restrictList L k w) i'=0 := by
      rw [← Zinc.one_eq L w ik.symm hi]
      have h := Y_cap L k i ik.symm w; rw [Xij_symm L k i,pik,H.rest i si.symm] at h
      omega
    have A : trace3 L k i' s' w=0 := by have := a w; omega
    have B : trace3 L k s' j' w=0 := by have := b w; omega
    have C₀ : trace3 L k j' l' w=0 := by have := c w; omega
    have g := local_of (restrict_double H.double k w) f t r A B C₀
    rw [← Zinc.one_eq L w jk.symm hj,← Zinc.one_eq L w kl hl,
      ← Zinc.one_eq L w sk.symm hs,H.anchor k sk.symm pks] at g
    exact g
  · intro w; have u := Y_cap L k j jk.symm w
    rw [H.rest j sj.symm,Xij_symm L k j,pjk] at u; exact u
  · intro w; have u := Y_cap L k l kl w
    rw [H.rest l sl.symm,pkl] at u; exact u
  · intro w; have := x.2 w; omega
  · rw [Y_sum L k l kl,H.rest l sl.symm,pkl]
  · exact y.1
  · have := z.1; omega

theorem exclude_hub (H : Hub L s o) (c : C L 2=10) : C L 3≠11 := by
  intro t
  obtain ⟨i,j,k,l,fr,h⟩ := support_tables H c t
  rcases thin h with ⟨p,q⟩|⟨p,q⟩
  · exact no_spoke H fr c p q
  · exact no_bridge H fr p q

end Ternary.Merlin
