import Ternary.CassowaryFace

/-! The energy inequality without a mass cutoff. -/
namespace Ternary.Cassowary
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Auk Eider Blackcap
variable {F : Map3} {T : Family}

theorem represents.low (h : represents F T) (m : size T≤8) :
    81*base+77*volume3 F ≤ energy F := by
  obtain ⟨s,e,f⟩ := arrange (fun i => (T i).length)
  let U := fun i => T (s.atOld i)
  let G := change sameLabels sameLabels s F
  have hs : represents G U := h.permute s
  have ht : (U 0).length+(U 1).length+(U 2).length≤8 :=
    Nat.le_trans (Nat.le_of_eq (s.sum (fun i => (T i).length))) m
  have ab := hs.parity 2 0 1 (by decide) (by decide) (by decide)
  have bc := hs.parity 0 1 2 (by decide) (by decide) (by decide)
  have k := small_sorted ab bc ht (test_pass3 e f ht)
  rw [←hs.build,subject,hs.volume] at k
  have hu : size U=size T := s.sum (fun i => (T i).length)
  have hg : energy G=energy F := change_energy _ _ _ _
  rw [hu,hg,←h.volume] at k
  exact k

theorem all_faces (h : Eider.Realized F) (m : 36≤volume3 F) :
    27*base+19*volume3 F ≤ face F := by
  obtain ⟨α,l,u,v,w,hp⟩ := h
  have ht := in_groups u v w hp
  exact ht.high (by rw [ht.volume] at m; omega)

/-- The price inequality includes all three distinguished axes,
uncapped, with repetitions in the realization allowed. -/
theorem grid (h : Eider.Realized F) : 81*base+57*volume3 F ≤ energy F := by
  by_cases m : 36≤volume3 F
  · have a := all_faces h m
    have b := all_faces h.rotate (by rw [volume_rotate]; exact m)
    have c := all_faces h.rotate.rotate (by rw [volume_rotate,volume_rotate]; exact m)
    rw [volume_rotate] at b
    rw [volume_rotate,volume_rotate] at c
    unfold energy; omega
  obtain ⟨α,l,u,v,w,hp⟩ := h
  have ht := in_groups u v w hp
  have := ht.low (by rw [ht.volume] at m; omega)
  omega

/-- The low-mass coefficient cannot be increased for this price. -/
def fifth : List LetterPair := [(0,0),(0,0),(0,0),(1,0),(2,0)]
def tight : Map3 := assemble (sheet []) (sheet []) (sheet fifth)

theorem tight_example :
    Eider.Realized tight ∧ volume3 tight=20 ∧ energy tight=81*base+1540 := by
  refine ⟨⟨LetterPair,fifth,Prod.fst,Prod.snd,fun _ => 2,?_⟩,?_⟩
  · decide +kernel
  decide +kernel

end Ternary.Cassowary
