import Ternary.RowanSharp

/-! The three kinds of cheapest four-face under a five-axis matching. -/
namespace Ternary.Spruce
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


structure Six where
  p : Nat
  q : Nat
  r : Nat
  s : Nat
  t : Nat
  u : Nat
  deriving DecidableEq

def wt (v : Six) := v.p+v.q+v.r+v.s+v.t+v.u
def hits (v w : Six) :=
  v.p == w.p && v.q == w.q && v.r == w.r &&
  v.s == w.s && v.t == w.t && v.u == w.u

theorem hits_iff {v w : Six} : hits v w = true ↔ v=w := by
  cases v; cases w
  simp [hits,and_assoc]

def seen (v : Six) (vs : List Six) := vs.any (hits v)

theorem seen_iff {v : Six} {vs : List Six} : seen v vs = true ↔ v ∈ vs := by
  simp [seen,List.any_eq_true,hits_iff]

def center : List Six := [
  ⟨0,0,4,4,0,0⟩, ⟨0,4,0,0,4,0⟩, ⟨4,0,0,0,0,4⟩]
def fixedSide : List Six := [
  ⟨0,0,0,0,0,4⟩, ⟨0,2,2,0,0,0⟩]
def regular : List Six := [
  ⟨0,0,0,0,3,4⟩, ⟨0,0,0,0,4,3⟩, ⟨0,0,0,3,0,4⟩, ⟨0,0,0,3,4,0⟩,
  ⟨0,0,0,4,0,3⟩, ⟨0,0,0,4,3,0⟩, ⟨0,0,3,4,0,0⟩, ⟨0,3,0,0,4,0⟩,
  ⟨3,0,0,0,0,4⟩]

def edges (L : List (Box 4)) (i j k l : Fin 4) : Six :=
  ⟨Xij L i j,Xij L i k,Xij L i l,Xij L j k,Xij L j l,Xij L k l⟩

def possible (a i j k l : Nat) (v : Six) :=
  Zinc.filter a i j k l v.p v.q v.r v.s v.t v.u &&
  (decide (a≠0 ∨ i≠3) || (decide (4 ≤ v.s ∨ 4 ≤ v.t ∨ 4 ≤ v.u)))

def collect (a i j k l n : Nat) (vs : List Six) :=
  upto (fun p => upto (fun q => upto (fun r => upto (fun s => upto (fun t =>
    let e : Six := ⟨p,q,r,s,t,n-p-q-r-s-t⟩
    !possible a i j k l e || seen e vs) (n-p-q-r-s)) (n-p-q-r)) (n-p-q)) (n-p)) n

private theorem collect_use {a i j k l n : Nat} {vs : List Six}
    (run : collect a i j k l n vs = true) (v : Six)
    (w : wt v=n) (ok : possible a i j k l v = true) : v ∈ vs := by
  obtain ⟨p,q,r,s,t,u⟩ := v
  change p+q+r+s+t+u=n at w
  unfold collect at run
  have z := upto_use (v:=p) run (by omega)
  have z := upto_use (v:=q) z (by omega)
  have z := upto_use (v:=r) z (by omega)
  have z := upto_use (v:=s) z (by omega)
  have z := upto_use (v:=t) z (by omega)
  rw [show n-p-q-r-s-t=u by omega] at z
  simpa only [ok,Bool.not_true,Bool.false_or,seen_iff] using z

set_option maxHeartbeats 24000000
private theorem runC : collect 2 0 0 0 0 8 center = true := by decide +kernel
private theorem runA : collect 0 2 3 0 0 4 fixedSide = true := by decide +kernel
private theorem runB : collect 0 3 0 0 0 7 regular = true := by decide +kernel

variable {L : List (Box 4)} {i j k l : Fin 4}

theorem weight (L : List (Box 4)) (fr : Joint.Frame i j k l) :
    wt (edges L i j k l) = C L 2 := (edge_sum fr L).symm

private theorem heavy {a b c u v w : Nat} {rs rt sr st tr ts : Prop}
    (t : a+b+c+u+v+w=7)
    (r : 3 ≤ a ∨ (3 ≤ u ∧ rs) ∨ (3 ≤ v ∧ rt))
    (s : 3 ≤ b ∨ (3 ≤ u ∧ sr) ∨ (3 ≤ w ∧ st))
    (q : 3 ≤ c ∨ (3 ≤ v ∧ tr) ∨ (3 ≤ w ∧ ts))
    (x : rs → sr → 4 ≤ u) (y : rt → tr → 4 ≤ v) (z : st → ts → 4 ≤ w) :
    4 ≤ u ∨ 4 ≤ v ∨ 4 ≤ w := by
  rcases r with r|⟨r,hr⟩|⟨r,hr⟩ <;>
    rcases s with s|⟨s,hs⟩|⟨s,hs⟩ <;>
    rcases q with q|⟨q,hq⟩|⟨q,hq⟩ <;>
    first | omega | (have := x (by assumption) (by assumption); omega) |
      (have := y (by assumption) (by assumption); omega) |
      (have := z (by assumption) (by assumption); omega)

theorem heavy_pair (h : Double L) (fr : Joint.Frame i j k l)
    (ha : C L 0 = 0) (hi : Xi L i=3) (hj : Xi L j=0) (hk : Xi L k=0) (hl : Xi L l=0)
    (hc : C L 2=7) : 4 ≤ Xij L j k ∨ 4 ≤ Xij L j l ∨ 4 ≤ Xij L k l := by
  have hw := edge_sum fr L
  obtain ⟨ij,ik,il,jk,jl,kl,cov⟩ := fr
  have hz : ∀ m, m ≠ i → Xi L m=0 := by
    intro m ne; rcases cov m with rfl|rfl|rfl|rfl <;> grind
  refine heavy (a:=Xij L i j) (b:=Xij L i k) (c:=Xij L i l) (by omega) ?_ ?_ ?_
    (both_cost h ha jk hj hk) (both_cost h ha jl hj hl) (both_cost h ha kl hk hl)
  · obtain ⟨r,hr,hu,hv⟩ := target h ha hi hz j (Ne.symm ij)
    rcases cov r with rfl|rfl|rfl|rfl <;> grind [Xij_symm]
  · obtain ⟨r,hr,hu,hv⟩ := target h ha hi hz k (Ne.symm ik)
    rcases cov r with rfl|rfl|rfl|rfl <;> grind [Xij_symm]
  · obtain ⟨r,hr,hu,hv⟩ := target h ha hi hz l (Ne.symm il)
    rcases cov r with rfl|rfl|rfl|rfl <;> grind [Xij_symm]

def Floor (v : Six) (n : Nat) (xs : List Six) : Prop :=
  n+2 ≤ wt v ∨ wt v=n ∧ v ∈ xs

theorem minimumC (h : Double L) (fr : Joint.Frame i j k l)
    (ha : C L 0=2) (hi : Xi L i=0) (hj : Xi L j=0) (hk : Xi L k=0) (hl : Xi L l=0) :
    Floor (edges L i j k l) 8 center := by
  have hb : C L 1=0 := by
    have x := sum_Xi L; rw [four_sum fr] at x; omega
  have lo := center_low h ha hb
  obtain ⟨m,hm⟩ := volume_low h
  have eq := weight L fr
  by_cases ht : C L 2=8
  · refine Or.inr ⟨eq.trans ht,collect_use runC _ (eq.trans ht) ?_⟩
    have g := Zinc.allowed h (by omega) fr
    rw [ha,hi,hj,hk,hl] at g
    refine Bool.and_eq_true_iff.mpr ⟨g,?_⟩
    rfl
  · exact Or.inl (by omega)

theorem minimumA (h : Double L) (fr : Joint.Frame i j k l)
    (ha : C L 0=0) (hi : Xi L i=2) (hj : Xi L j=3) (hk : Xi L k=0) (hl : Xi L l=0) :
    Floor (edges L i j k l) 4 fixedSide := by
  have hb : C L 1=5 := by
    have x := sum_Xi L; rw [four_sum fr] at x; omega
  have lo := anchored h ha (Ne.symm fr.1) hj hi hb
  obtain ⟨m,hm⟩ := volume_low h
  have eq := weight L fr
  by_cases ht : C L 2=4
  · refine Or.inr ⟨eq.trans ht,collect_use runA _ (eq.trans ht) ?_⟩
    have g := Zinc.allowed h (by omega) fr
    rw [ha,hi,hj,hk,hl] at g
    refine Bool.and_eq_true_iff.mpr ⟨g,?_⟩
    rfl
  · exact Or.inl (by omega)

theorem minimumB (h : Double L) (fr : Joint.Frame i j k l)
    (ha : C L 0=0) (hi : Xi L i=3) (hj : Xi L j=0) (hk : Xi L k=0) (hl : Xi L l=0) :
    Floor (edges L i j k l) 7 regular := by
  have hb : C L 1=3 := by
    have x := sum_Xi L; rw [four_sum fr] at x; omega
  have lo := off_low h ha hb
  obtain ⟨m,hm⟩ := volume_low h
  have eq := weight L fr
  by_cases ht : C L 2=7
  · refine Or.inr ⟨eq.trans ht,collect_use runB _ (eq.trans ht) ?_⟩
    have g := Zinc.allowed h (by omega) fr
    rw [ha,hi,hj,hk,hl] at g
    refine Bool.and_eq_true_iff.mpr ⟨g,?_⟩
    exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true (heavy_pair h fr ha hi hj hk hl ht)))
  · exact Or.inl (by omega)

end Ternary.Spruce
