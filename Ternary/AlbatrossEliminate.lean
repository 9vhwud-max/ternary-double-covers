import Ternary.AlbatrossCross

/-! Exclude every surviving pair and triple array. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Sora (Hub)
open Finch (pairs5 triples5 edgeList faceList count12 count23)
open Zinc (Keeps Five)
variable {L : List (Box 5)} {s i j k l : Fin 5} {o : Fin 5 → Z}

set_option maxHeartbeats 75000000 in
theorem high_left :
    full (p2 ⟨4,2,0,0,0,2,0,4,0,0⟩)
      (q2 ⟨4,2,0,0,0,2,0,4,0,0⟩ ⟨0,0,0,1,3,0,1,0,3,0⟩)=false := by
  decide +kernel

set_option maxHeartbeats 75000000 in
theorem high_right :
    full (p0 ⟨4,2,0,0,0,2,0,4,0,0⟩)
      (q0 ⟨4,2,0,0,0,2,0,4,0,0⟩ ⟨1,1,0,0,3,0,0,0,3,0⟩)=false := by
  decide +kernel

set_option maxHeartbeats 5500000 in
theorem eliminate (H : Hub L s o) (fr : Five s i j k l)
    (h : wanted (pairs5 L i j k l s) (triples5 L i j k l s)=true) : False := by
  simp only [wanted,Bool.or_eq_true,Bool.and_eq_true,identical_iff] at h
  rcases h with ⟨hp,hq⟩|⟨hp,hq⟩
  · apply isolated H fr (read4 H fr hp hq) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact observed H fr (read0 H fr hp hq) (by decide) (by decide +kernel)
  rcases hq with ((hq|hq)|hq)|hq
  · apply isolated H fr (read4 H fr hp hq) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact observed H fr (read0 H fr hp hq) (by decide) (by decide +kernel)
  · apply no_cross H.double (i:=i) (j:=j) (k:=k) (l:=l) (s:=s)
    · exact observed H fr (read0 H fr hp hq) (by decide) (by decide +kernel)
    · exact observed H (Merlin.third_first fr) (read2 H fr hp hq) (by decide) (by decide +kernel)
  · exact rejected H (Merlin.third_first fr) (read2 H fr hp hq) (by decide) high_left
  · exact rejected H fr (read0 H fr hp hq) (by decide) high_right

end Ternary.Albatross
