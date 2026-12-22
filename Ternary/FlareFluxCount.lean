import Ternary.FlareFluxView
namespace Ternary.FlareFlux
open Lower Chart SupportCode CometInd CometCore DawnMix EmberPattern EmberLedger Active Active.Refine Beacon
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 3000000
variable {d : Nat}

variable {A S M : List (Box (d+3))}

noncomputable def intercell (U : Panel d) := grid (far U adj)
noncomputable def adjacent (S : List (Box (d+3))) :=
  intercell (panel S) + intercell (rotate (panel S))

theorem acrossTotal (U : Panel d) :
    census 1 1 (fun x => grid (far U (lit x))) = 2^d * intercell U := by
  simp only [grid,far,tri,census_add,acrossPrice,intercell,Nat.mul_add]

theorem nearTotal (S : List (Box (d+3))) :
    census 1 1 (fun x => cube (near (panel S) (lit x))) = 2^d * links S := by
  simp only [cube,near,tri,census_add,liveCount,links,panel,Nat.mul_add]

theorem seenTotal (S : List (Box (d+3))) :
    census 1 1 (fun x => cube (seen (panel S) x)) = 2^d * DawnMix.cost S := by
  rw [←lengths]
  simp only [cube,seen,tri,census_add,census_count,panel,Nat.mul_add]

theorem general (h : Mixed (A++S) M) (p : Pairs A) :
    9*2^d ≤ A.length + links S + DawnMix.cost M + adjacent S := by
  have a := census_mono 1 1 (localGraph h p)
  rw [census_const,census_add,census_add,census_add,census_add,
      marksTotal,nearTotal,seenTotal,acrossTotal,acrossTotal] at a
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_left_comm, ←Nat.mul_pow, adjacent,Nat.mul_add,Nat.mul_add,Nat.mul_add,
    Nat.mul_add]
  simpa only [Nat.add_assoc] using a

theorem sparse (h : Mixed (A++S) M) (p : Pairs A)
    (budget : links S + adjacent S + DawnMix.cost M ≤ S.length + M.length + 2^d) :
    2^(d+3) ≤ (A++S).length + M.length := by
  have a := general h p
  rw [List.length_append,Nat.pow_add];omega

end Ternary.FlareFlux
