import Ternary.GallinuleJoint

namespace Ternary.Gallinule
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}
open Eider
open Flamingo

/-! A ternary resampling and the repeated-index correction in the fork inequality. -/

section
theorem opens_at (h : Cell L J v) (hi : i∈J) (hk : k∈J)
    (e : Opens L v k i) :
    halfAt L v=0 ∧ loadAt L v i=2 ∧ loadAt L v k=0 := by
  obtain ⟨x,hx⟩ := h.letter i hi
  obtain ⟨z,hz⟩ := h.letter k hk
  have val := e.1 z
  rw [at_letter hz] at val
  have emp : loadAt L v k=0 := by simp [loadAt,lineSum,sum3,e.1]
  have ne : i≠k := by
    intro eq; subst i
    obtain ⟨a,_,ax,_⟩ := other_two x
    have he := e.2 a (by simpa [hx] using ax) z
    rw [child_same,e.1] at he
    omega
  have oth (a : Ink) (ha : a≠x) : halfAt L (child v i a)=1 := by
    have he := e.2 a (by simpa [hx] using ha) z
    rw [children ne,at_letter hz] at he
    exact he
  obtain ⟨a,b,ax,bx,ab⟩ := other_two x
  refine ⟨val,?_,emp⟩
  rw [loadAt,lineSum,shuffled _ ax bx ab,at_letter hx,val,oth a ax,oth b bx]

theorem door_cost (h : Cell L J v) (hi : i∈J) (hk : k∈J) :
    door L v k i≤rim L v i ∧ rim L v k*door L v k i=0 := by
  by_cases o : Opens L v k i
  · have q := opens_at h hi hk o
    simp [door,o,rim,q.1,q.2.1,q.2.2]
  simp [door,o]

theorem closed (h : Cell L J v) (hi : i∈J) : door L v i i=0 := by
  by_cases e : Opens L v i i
  · have := opens_at h hi hi e; omega
  simp [door,e]

noncomputable def repeatFee (L : List (Box d)) (v : Window d) (i j k : Fin d) :=
  if j=i then door L v k i else 0

/-- Keep all three orientations in one summand. -/
def cycle3 (f : Fin d → Fin d → Fin d → Nat) (i j k : Fin d) :=
  f i j k + f j k i + f k i j

theorem repeated (h : Cell L J v) (_hi : i∈J) (_hj : j∈J) (hk : k∈J)
    (he : i=j ∨ i=k ∨ j=k) : prongs L v i j k≤repeatFee L v i j k := by
  rcases he with e|e|e
  · subst j
    simp only [prongs,repeatFee,ite_true]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (door_bound L v k i)) (by simp)
  · subst i; simp [prongs,closed h hk]
  subst j; simp [prongs,closed h hk]

theorem on_three (i j k : Fin d) (f : Weight d) :
    sumOn i j k f=lineSum k (lineSum j (lineSum i f)) := by
  funext w
  change sum3 (fun z => area (sheet i j f (child w k z)))=_
  simp only [sheet_area]
  rfl

variable (P : Field L J)

theorem fork_payment (hi : i∈J) (hj : j∈J) (hk : k∈J) :
    4*P.sum (fun w => cycle3 (prongs L w) i j k) ≤ 3*P.sum (tollAt L i j k)+
      4*P.sum (fun w => cycle3 (repeatFee L w) i j k) := by
  by_cases he : i=j ∨ i=k ∨ j=k
  · have hz : P.sum (fun w => cycle3 (prongs L w) i j k) ≤
        P.sum (fun w => cycle3 (repeatFee L w) i j k) := by
      apply P.le
      intro w h
      exact Nat.add_le_add (Nat.add_le_add (repeated h hi hj hk he)
        (repeated h hj hk hi (by grind))) (repeated h hk hi hj (by grind))
    omega
  have b := P.le fun v h => sharp_price h hi hj hk (by grind) (by grind) (by grind)
  rw [P.mul,P.mul,on_three,on_three,P.shift k hk,P.shift k hk,P.shift j hj,P.shift j hj,
    P.shift i hi,P.shift i hi] at b
  change 4*P.sum (forksAt L i j k)≤_
  omega
end

/-! The fork moment on the same field as the joint planar estimate. -/

section
open Dotterel

noncomputable def spread2 (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  total J (fun k => (total J (door L v k))^2)

def offSquare (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  storm L v*(total J (off L v))^2

theorem rotate_total (J : List (Fin d)) (f : Fin d → Fin d → Fin d → Nat) :
    tripleTotal J f=tripleTotal J (fun i j k => f j k i) := by
  unfold tripleTotal
  have e (i : Fin d) : total J (fun j => total J (f i j)) =
      total J (fun k => total J (fun j => f i j k)) := transpose J J (f i)
  simp only [e]
  exact transpose J J (fun i k => total J (fun j => f i j k))

theorem cycles (J : List (Fin d)) (f : Fin d → Fin d → Fin d → Nat) :
    tripleTotal J (cycle3 f) = 3*tripleTotal J f := by
  have a := rotate_total J f
  have b := rotate_total J (fun i j k => f j k i)
  have e : tripleTotal J (cycle3 f)=tripleTotal J f+
      tripleTotal J (fun i j k => f j k i)+tripleTotal J (fun i j k => f k i j) := by
    unfold tripleTotal cycle3
    simp only [total_plus]
  rw [e,←b,←a]
  omega

theorem sum_prongs (L : List (Box d)) (J : List (Fin d)) (v : Window d) :
    tripleTotal J (prongs L v)=spread2 L J v := by
  rw [rotate_total]
  simp only [tripleTotal,prongs,total_scale,scale_back,spread2,Nat.pow_two]

theorem sum_repeat (L : List (Box d)) (v : Window d) (hj : J.Nodup) :
    tripleTotal J (repeatFee L v)=opensAt L J v := by
  rw [rotate_total]
  exact equal_on J fun k _ => equal_on J fun _ hi => delta_list hj hi _

theorem sum_tolls (L : List (Box d)) (v : Window d) (J : List (Fin d)) :
    tripleTotal J (fun i j k => tollAt L i j k v)=
    J.length^3*storm L v+3*J.length*offSquare L J v := by
  simp only [tripleTotal,tollAt,weight3,total_scale,total_plus,total_const,scale_back,
    offSquare]
  grind

theorem opens_bound (h : Cell L J v) :
    opensAt L J v≤J.length*rims L J v := by
  have e := total_le J _ _ (fun k hk =>
    total_le J _ _ fun i hi => (door_cost h hi hk).1)
  rw [total_const,Nat.mul_comm] at e
  exact e

variable (P : Field L J)

/-- The second moment of the number of openers per direction, on the
same field as the planar estimate. -/
theorem forks :
    4*P.sum (spread2 L J) ≤ J.length^3*P.sum (storm L)+
      3*J.length*P.sum (offSquare L J)+4*P.sum (opensAt L J) := by
  let f : Window d → Fin d → Fin d → Fin d → Nat :=
    fun w i j k => tollAt L i j k w
  have e : 4*P.sum (fun w => tripleTotal J (cycle3 (prongs L w))) ≤
      3*P.sum (fun w => tripleTotal J (f w))+
      4*P.sum (fun w => tripleTotal J (cycle3 (repeatFee L w))) := by
    have a := total_le J _ _ fun i hi =>
      total_le J _ _ fun j hj => total_le J _ _ fun k hk => fork_payment P hi hj hk
    simp only [total_scale,total_plus] at a
    simp only [tripleTotal,P.swap]
    exact a
  simp only [cycles,sum_prongs,sum_repeat L _ P.nodup,f,sum_tolls,P.add,P.mul] at e
  omega

theorem forks_relaxed :
    4*P.sum (spread2 L J) ≤ J.length^3*P.sum (storm L)+
      3*J.length*P.sum (offSquare L J)+4*(J.length*P.sum (rims L J)) := by
  have h := P.le (fun _ hv => opens_bound hv)
  rw [P.mul] at h
  change P.sum (opensAt L J)≤J.length*P.sum (rims L J) at h
  have := forks P
  omega
end

end Ternary.Gallinule
