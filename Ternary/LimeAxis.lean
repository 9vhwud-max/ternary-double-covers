import Ternary.LimeTriangle

namespace Ternary.Lime
open Lower Chart DawnMix CometCore CometInd HaloAxis
set_option maxHeartbeats 2400000
variable {d : Nat}

def Tricolor (a b c : Side) : Prop :=
  match a,b,c with
  | .omitOne u,.omitOne v,.omitOne w => u≠v ∧ u≠w ∧ v≠w
  | _,_,_ => False

theorem colors {a b c : Side} (h : Tricolor a b c) :
    ∃ u v w, a=.omitOne u ∧ b=.omitOne v ∧ c=.omitOne w ∧ u≠v ∧ u≠w ∧ v≠w := by
  cases a <;> cases b <;> cases c <;> simp [Tricolor] at h ⊢
  exact h

private theorem digit (a b c : Side)
    (p : ∃ x, a.hit x ≠ 0 ∧ b.hit x ≠ 0) (q : ∃ x, a.hit x ≠ 0 ∧ c.hit x ≠ 0)
    (r : ∃ x, b.hit x ≠ 0 ∧ c.hit x ≠ 0) (notri : ¬ Tricolor a b c) :
    ∃ x, a.hit x = 1 ∧ b.hit x = 1 ∧ c.hit x = 1 := by
  revert p q r notri
  cases a <;> cases b <;> cases c <;>
    rename_i i j k <;> simp only [Tricolor,not_false_eq_true,true_implies] <;>
    revert i j k <;> decide +kernel

private theorem project {a b : Box (d+1)} (p : live a b) :
    (∃ x, a.1.hit x ≠ 0 ∧ b.1.hit x ≠ 0) ∧ live (d:=d) a.2 b.2 := by
  obtain ⟨t,k⟩ := p
  simp only [inter,hit] at k
  refine ⟨⟨t.1,?_,?_⟩,t.2,?_⟩
  · intro h;simp [h] at k
  · intro h;simp [h] at k
  · unfold inter;rw [Nat.mul_mul_mul_comm] at k
    intro h;simp [h] at k

private theorem helly {a b c : Box d} (p : live a b) (q : live a c) (r : live b c)
    (ok : ∀ i, ¬ Tricolor (axis a i) (axis b i) (axis c i)) :
    ∃ t, hit a t = 1 ∧ hit b t = 1 ∧ hit c t = 1 := by
  induction d with
  | zero => exact ⟨(),rfl,rfl,rfl⟩
  | succ d ih =>
    obtain ⟨x,i,j,k⟩ := digit a.1 b.1 c.1 (project p).1 (project q).1 (project r).1 (ok 0)
    obtain ⟨y,s,t,u⟩ := ih (project p).2 (project q).2 (project r).2 (fun i => ok i.succ)
    exact ⟨(x,y),by simp [hit,i,j,k,s,t,u]⟩

theorem colorAxis {A : List (Box d)} (p : Twice A)
    (dense : A.length*A.length < 4*CometInd.edges A) :
    ∃ i a b c R, A.Perm (a::b::c::R) ∧ live a b ∧ live a c ∧ live b c ∧
      Tricolor (axis a i) (axis b i) (axis c i) := by
  have t : Triangle A := Classical.byContradiction fun h => Nat.not_lt_of_ge (mantel h) dense
  obtain ⟨a,b,c,R,h,x,y,z⟩ := t
  apply Classical.byContradiction;intro no
  obtain ⟨t,u,v,w⟩ := helly x y z (fun i l => no ⟨i,a,b,c,R,h,x,y,z,l⟩)
  have e := p t
  rw [KiteCore.tallyPerm h] at e
  simp [tally,u,v,w] at e
  omega

theorem scarce {A M : List (Box (d+1))} (lo : KiteCore.Local A M) (h : Mixed A M)
    (bad : A.length+M.length < 2^(d+1)) (s : A.length = 8) (i : Fin (d+1)) :
    total A (flag i) = 0 ∨ 6 ≤ total A (flag i) := by
  obtain ⟨g,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt bad)
  have z := Kite.polynomial h lo i e.symm
  let n := total A (flag i)
  change 12*g+6*n ≤ 2*A.length+n*n at z
  by_cases k : n=0 ∨ 6 ≤ n
  · exact k
  rcases (show n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 by omega) with l|l|l|l|l <;>
    rw [l] at z <;> omega

theorem allPairs {A M : List (Box (d+1))} (lo : KiteCore.Local A M) (h : Mixed A M)
    (bad : A.length+M.length < 2^(d+1)) (s : A.length = 8) :
    ∃ i, ∀ b ∈ A, ∃ v, axis b i = .omitOne v := by
  have e := EmberLift.edgeDemand (k:=1) h (by omega)
  obtain ⟨i,a,b,c,R,p,_,_,_,tri⟩ := colorAxis (EmberLift.twice h) (by rw [s];omega)
  obtain ⟨u,v,w,x,y,z,_⟩ := colors tri
  have t := total_le R (flag i) (fun _ => 1) (fun b _ => by
    have := Flare.sizes (axis b i);unfold flag;omega)
  rw [total_const,Nat.one_mul] at t
  have k : total A (flag i) ≤ 5 := by
    rw [permSum p,total_cons,total_cons,total_cons]
    have f (r : Fin 3) : 2-size (.omitOne r)=0 := by revert r;decide
    rw [p.length_eq] at s
    simp only [List.length_cons] at s
    unfold flag at *
    rw [x,y,z,f,f,f];omega
  have l := (scarce lo h bad s i).resolve_right (by omega)
  refine ⟨i,fun b m => ?_⟩
  cases q : axis b i with
  | omitOne j => exact ⟨j,rfl⟩
  | one j =>
    have f (r : Fin 3) : 2-size (.one r)=1 := by revert r;decide
    have a := member (flag i) m
    unfold flag at a l;rw [q,f] at a;omega

end Ternary.Lime
