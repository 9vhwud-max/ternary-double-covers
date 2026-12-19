import Ternary.MatchPairs
import Ternary.JointNine

namespace Ternary.Joint
open Lower Chart

def Frame (s j k l : Fin 4) : Prop :=
  s ≠ j ∧ s ≠ k ∧ s ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
    ∀ i : Fin 4, i = s ∨ i = j ∨ i = k ∨ i = l

theorem frame {s j : Fin 4} (h : s ≠ j) : ∃ k l, Frame s j k l := by
  have aux : ∀ s j : Fin 4, s ≠ j → ∃ k l, s ≠ j ∧ s ≠ k ∧ s ≠ l ∧
    j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ ∀ i : Fin 4, i = s ∨ i = j ∨ i = k ∨ i = l := by decide +kernel
  exact aux s j h

theorem four_sum {s j k l : Fin 4} (hf : Frame s j k l) (f : Fin 4 → Nat) :
    sumI f = f s + f j + f k + f l := by
  rcases hf with ⟨a,b,c,d,e,g,h⟩
  have eq : f = fun i => f s*(if i=s then 1 else 0) + f j*(if i=j then 1 else 0) +
      f k*(if i=k then 1 else 0) + f l*(if i=l then 1 else 0) := by
    funext i
    rcases h i with rfl|rfl|rfl|rfl <;> grind
  have := congrArg sumI eq
  simpa only [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] using this

theorem edge_sum {s j k l : Fin 4} (hf : Frame s j k l) (L : List (Box 4)) :
    C L 2 = Xij L s j + Xij L s k + Xij L s l + Xij L j k + Xij L j l + Xij L k l := by
  have h := sum_Xij L
  have diag (i : Fin 4) : Xij L i i = 0 := by simp [Xij]
  rw [four_sum hf, four_sum hf (Xij L s),four_sum hf (Xij L j),four_sum hf (Xij L k),
    four_sum hf (Xij L l),diag,diag,diag,diag,Xij_symm L j s,Xij_symm L k s,
    Xij_symm L l s,Xij_symm L k j,Xij_symm L l j,Xij_symm L l k] at h
  omega

private theorem on_zero {L : List (Box 4)} (h : Double L) (ha : C L 0 = 0)
    {s j k l : Fin 4} (hf : Frame s j k l) (hs : Xi L s = 3) (hj : Xi L j = 2)
    (hk : Xi L k = 0) (hl : Xi L l = 0) :
    2 ≤ Xij L k s + Xij L k j + Xij L k l ∧
    (Xij L k j = 0 → 3 ≤ Xij L k s + Xij L k j + Xij L k l) := by
  have low (v : Fin 3) : 3 ≤ Y L k s v + Y L k j v + Y L k l v ∧
      (Y L k j v = 2 → 5 ≤ Y L k s v + Y L k j v + Y L k l v) := by
    have hv := odd_row h ha k hk v
    have hy : Y L k k v = 0 := by simp [Y,total_const]
    rw [four_sum hf,hy] at hv
    have := Y_ne_one h ha k hk s v
    have := Y_ne_one h ha k hk j v
    have := Y_ne_one h ha k hk l v
    omega
  rcases hf with ⟨_,b,_,d,_,f,_⟩
  have a := Y_sum L k s (Ne.symm b)
  have t := Y_sum L k j (Ne.symm d)
  have u := Y_sum L k l f
  rw [sum3] at a t u
  have := low 0
  have := low 1
  have := low 2
  have := Y_ne_one h ha k hk j 0
  have := Y_ne_one h ha k hk j 1
  have := Y_ne_one h ha k hk j 2
  omega

theorem anchored {L : List (Box 4)} (h : Double L) (ha : C L 0 = 0)
    {s j : Fin 4} (hn : s ≠ j) (hs : Xi L s = 3) (hj : Xi L j = 2) (hb : C L 1 = 5) :
    4 ≤ C L 2 := by
  obtain ⟨k,l,hf⟩ := frame hn
  have hf' : Frame s j l k := by unfold Frame at *; grind
  have a := sum_Xi L
  rw [four_sum hf] at a
  have hk : Xi L k = 0 := by omega
  have hl : Xi L l = 0 := by omega
  have b := on_zero h ha hf hs hj hk hl
  have c := on_zero h ha hf' hs hj hl hk
  rw [Xij_symm L k s,Xij_symm L k j] at b
  rw [Xij_symm L l s,Xij_symm L l j,Xij_symm L l k] at c
  have := edge_sum hf L
  obtain ⟨m,hm⟩ := volume_low h
  omega

private theorem numeric {a b c u v w : Nat} {rs rt sr st tr ts : Prop}
    (t : a+b+c+u+v+w=7)
    (r : 3 ≤ a ∨ (3 ≤ u ∧ rs) ∨ (3 ≤ v ∧ rt))
    (s : 3 ≤ b ∨ (3 ≤ u ∧ sr) ∨ (3 ≤ w ∧ st))
    (q : 3 ≤ c ∨ (3 ≤ v ∧ tr) ∨ (3 ≤ w ∧ ts))
    (x : rs → sr → 4 ≤ u) (y : rt → tr → 4 ≤ v) (z : st → ts → 4 ≤ w) :
    b+c=0 ∨ (b+c=3 ∧ 4 ≤ u+v) := by
  rcases r with r|⟨r,hr⟩|⟨r,hr⟩ <;>
    rcases s with s|⟨s,hs⟩|⟨s,hs⟩ <;>
    rcases q with q|⟨q,hq⟩|⟨q,hq⟩ <;>
    first | omega | (have := x (by assumption) (by assumption); omega) |
      (have := y (by assumption) (by assumption); omega) |
      (have := z (by assumption) (by assumption); omega)

theorem off_shape {L : List (Box 4)} (h : Double L) (ha : C L 0 = 0)
    {s j k l : Fin 4} (hf : Frame s j k l)
    (hj : Xi L j = 3) (hb : C L 1 = 3) (hc : C L 2 = 7) :
    Xij L j k + Xij L j l = 0 ∨
      (Xij L j k + Xij L j l = 3 ∧ 4 ≤ Xij L s k + Xij L s l) := by
  have hz : ∀ i, i ≠ j → Xi L i = 0 := by
    obtain ⟨p,hp,ho⟩ := star h ha hb
    have : j = p := by apply Classical.byContradiction; intro hn; have := ho j hn; omega
    subst p; exact ho
  have hx := edge_sum hf L
  rcases hf with ⟨a,b,c,d,e,f,all⟩
  have hs := hz s a
  have hk := hz k (Ne.symm d)
  have hl := hz l (Ne.symm e)
  refine numeric (a := Xij L s j) (w := Xij L k l) (by omega) ?_ ?_ ?_
    (both_cost h ha b hs hk) (both_cost h ha c hs hl) (both_cost h ha f hk hl)
  · obtain ⟨t,ht,hu,hv⟩ := target h ha hj hz s a
    rcases all t with rfl|rfl|rfl|rfl <;> grind
  · obtain ⟨t,ht,hu,hv⟩ := target h ha hj hz k (Ne.symm d)
    rw [Xij_symm L k t] at hu
    rcases all t with rfl|rfl|rfl|rfl <;> grind [Xij_symm]
  · obtain ⟨t,ht,hu,hv⟩ := target h ha hj hz l (Ne.symm e)
    rw [Xij_symm L l t] at hu
    rcases all t with rfl|rfl|rfl|rfl <;> grind

theorem off_low {L : List (Box 4)} (h : Double L) (ha : C L 0 = 0) (hb : C L 1 = 3) :
    7 ≤ C L 2 := by
  obtain ⟨s,hs,ho⟩ := star h ha hb
  have := (matching_bound h ha hs ho).1
  obtain ⟨m,hm⟩ := volume_low h
  omega

theorem center_low {L : List (Box 4)} (h : Double L) (ha : C L 0 = 2) (hb : C L 1 = 0) :
    8 ≤ C L 2 := by
  have e (x : Box 4) : Step.budget 4 (fun t => if t = 3 then 1 else 0) (pairs x) =
      100800*(if pairs x=0 then 1 else 0) +
      100800*(if pairs x=1 then 1 else 0) + 50400*(if pairs x=2 then 1 else 0) := by
    have aux : ∀ k : Fin 5, Step.budget 4 (fun t => if t = 3 then 1 else 0) k.val =
      100800*(if k.val=0 then 1 else 0) +
      100800*(if k.val=1 then 1 else 0) + 50400*(if k.val=2 then 1 else 0) := by decide +kernel
    exact aux ⟨pairs x,Nat.lt_succ_of_le (pairs_le x)⟩
  have hl := Step.layer (fun t => if t=3 then 1 else 0) h
  have hv : allWeight 4 (fun t => 50400*(if t = 3 then 1 else 0)) 0 = 604800 := by decide +kernel
  unfold Step.budget at e
  simp only [e,total_plus,total_scale,hv] at hl
  unfold C at *
  omega

end Ternary.Joint
