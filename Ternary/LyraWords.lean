import Ternary.LyraLine

/-! Realize all triples of positive distances with sum 2k+1 and each entry at most k. -/
namespace Ternary.Lyra
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

variable {n : Nat}

theorem head_pairs (a : Box n) (u : Fin 3) : pairs (head u a) = pairs a+1 := rfl

theorem head_distance (a b : Box n) (u v : Fin 3) :
    distance (head u a) (head v b) = (if u=v then 0 else 1)+distance a b := by
  simp only [distance,sumI,head,axis,Fin.cases_zero,Fin.cases_succ,diff]

private theorem tail (n r s t : Nat) (h : r+s+t=n) :
    ∃ a b c : Box n, hit a (fixed n)=1 ∧ hit b (fixed n)=1 ∧ hit c (fixed n)=1 ∧
      pairs a=n ∧ pairs b=n ∧ pairs c=n ∧
      distance a b=s+t ∧ distance a c=r+t ∧ distance b c=r+s := by
  induction n generalizing r s t with
  | zero =>
    have : r=0 := by omega
    have : s=0 := by omega
    have : t=0 := by omega
    subst r; subst s; subst t
    exact ⟨(),(),(),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    have j (a : Box n) (ha : hit a (fixed n)=1) (u : Fin 3) (hu : u≠2) :
        hit (head u a) (fixed (n+1)) = 1 := by
      change (Side.omitOne u).hit 2 * hit a (fixed n) = 1
      simp [Side.hit,Ne.symm hu,ha]
    by_cases e : 0<r
    · obtain ⟨a,b,c,ha,hb,hc,pa,pb,pc,x,y,z⟩ := ih (r-1) s t (by omega)
      refine ⟨head 0 a,head 0 b,head 1 c,j a ha 0 (by decide),j b hb 0 (by decide),
        j c hc 1 (by decide),?_,?_,?_,?_,?_,?_⟩ <;>
        simp [head_pairs,head_distance,pa,pb,pc,x,y,z] <;> omega
    by_cases f : 0<s
    · obtain ⟨a,b,c,ha,hb,hc,pa,pb,pc,x,y,z⟩ := ih r (s-1) t (by omega)
      refine ⟨head 0 a,head 1 b,head 0 c,j a ha 0 (by decide),j b hb 1 (by decide),
        j c hc 0 (by decide),?_,?_,?_,?_,?_,?_⟩ <;>
        simp [head_pairs,head_distance,pa,pb,pc,x,y,z] <;> omega
    · obtain ⟨a,b,c,ha,hb,hc,pa,pb,pc,x,y,z⟩ := ih r s (t-1) (by omega)
      refine ⟨head 1 a,head 0 b,head 0 c,j a ha 1 (by decide),j b hb 0 (by decide),
        j c hc 0 (by decide),?_,?_,?_,?_,?_,?_⟩ <;>
        simp [head_pairs,head_distance,pa,pb,pc,x,y,z] <;> omega

theorem realize (n x y z : Nat) (hx : x≤n+1) (hy : y≤n+1) (hz : z≤n+1)
    (h : x+y+z = 2*(n+1)+1) :
    ∃ (L : List (Box (n+1))) (a b c : Box n),
      Double L ∧ units L (row n) = [] ∧ edges L (row n) 0 = triple a b c ∧
      pairs (head 0 a)=n+1 ∧ pairs (head 1 b)=n+1 ∧ pairs (head 2 c)=n+1 ∧
      distance (head 0 a) (head 1 b)=x ∧ distance (head 0 a) (head 2 c)=y ∧
      distance (head 1 b) (head 2 c)=z := by
  obtain ⟨a,b,c,ha,hb,hc,pa,pb,pc,e,f,g⟩ :=
    tail n (n+1-x) (n+1-y) (n+1-z) (by omega)
  obtain ⟨L,l,u,v⟩ := complete a b c ha hb hc
  refine ⟨L,a,b,c,l,u,v,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [head_pairs,head_distance,pa,pb,pc,e,f,g] <;> omega

end Ternary.Lyra
