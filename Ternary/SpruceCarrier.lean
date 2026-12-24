import Ternary.SpruceLaws

/-! A common triple carrier must respect both cuts; all counts are multiplicities. -/
namespace Ternary.Spruce
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


variable {d : Nat}

def tri (L : List (Box d)) (i j k : Fin d) :=
  total L (fun b => if pairs b=3 then
    isPair (axis b i)*isPair (axis b j)*isPair (axis b k) else 0)

theorem swap12 (L : List (Box d)) (i j k : Fin d) :
    tri L i j k = tri L j i k := by
  unfold tri
  apply congrArg (total L)
  funext b; rw [Nat.mul_comm (isPair (axis b i)) (isPair (axis b j))]

theorem swap23 (L : List (Box d)) (i j k : Fin d) :
    tri L i j k = tri L i k j := by
  unfold tri
  apply congrArg (total L)
  funext b; rw [Nat.mul_assoc,Nat.mul_comm (isPair (axis b j)) (isPair (axis b k)),← Nat.mul_assoc]

theorem triple_balance (L : List (Box (d+1))) {i j k : Fin (d+1)}
    (ij : i ≠ j) (ik : i ≠ k) (ne : j ≠ k) :
    cell L i j k = Xij L j k+2*tri L i j k := by
  simp only [tri,Xij,ne,ite_false,cell,← total_scale,← total_plus]
  apply congrArg (total L)
  funext b
  obtain ⟨p,hp⟩ := keep i j ij
  obtain ⟨q,hq⟩ := keep i k ik
  have np := separate (i:=i) (p:=p) (q:=q) hp hq ne
  have lo : isPair (axis b j)+isPair (axis b k) ≤ pairs (shrink b i) := by
    rw [← hp, ← hq, ← sumI_pairs]
    have a := sumI_mono (fun x => show isPair (axis (shrink b i) p)*(if x=p then 1 else 0)+
        isPair (axis (shrink b i) q)*(if x=q then 1 else 0) ≤ isPair (axis (shrink b i) x) by
      by_cases z : x=p
      · simp [z,np]
      by_cases y : x=q
      · simp [y,Ne.symm np]
      simp [z,y])
    simpa only [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] using a
  have e := pairs_shrink b i
  cases h : axis b i <;> cases g : axis b j <;> cases f : axis b k <;>
    simp [h,g,f,isPair] at lo e ⊢ <;> grind

variable {i j k : Fin (d+1)} {u v : Fin d}

theorem triple_cap (L : List (Box (d+1))) (hj : Keeps i j u) (hk : Keeps i k v)
    (ne : j ≠ k) (w : Fin 3) :
    Xij (restrictList L i w) u v ≤ Xij L j k + tri L i j k := by
  have uv := separate hj hk ne
  simp only [Xij,ne,uv,ite_false,restrict_total,tri,← total_plus]
  apply total_le
  intro b _
  rw [hj b,hk b]
  have e := pairs_shrink b i
  cases h : axis b i <;> simp [h,Side.hit,isPair] at e ⊢ <;> split <;> simp <;> grind

theorem restrict_rib (L : List (Box (d+1))) (hj : Keeps i j u) (hk : Keeps i k v)
    (ij : i ≠ j) (ik : i ≠ k) (ne : j ≠ k) :
    Rib (Xij L j k) (tri L i j k) (Xij (restrictList L i 0) u v)
      (Xij (restrictList L i 1) u v) (Xij (restrictList L i 2) u v) :=
  ⟨(cell_eq L hj hk ne).trans (triple_balance L ij ik ne),
    triple_cap L hj hk ne _,triple_cap L hj hk ne _,triple_cap L hj hk ne _⟩

/-- If a column in the first slice is lit, then the responsible carrier
is either already a singleton column, an old edge, or visible in the
crossing slice. No dimensions or rank totals are prescribed. -/
theorem cross_charge (L : List (Box (d+1))) (hj : Keeps i j u) (hk : Keeps i k v)
    {x y : Fin d} (hi : Keeps j i x) (hy : Keeps j k y)
    (ik : i ≠ k) (ne : j ≠ k) (r w : Fin 3) :
    Y (restrictList L i r) u v w ≤ Xi (restrictList L i r) v +
      Xij L j k + Xij (restrictList L j w) x y := by
  have uv := separate hj hk ne
  have xy := separate hi hy ik
  simp only [Y,Xi,Xij,uv,xy,ne,ite_false,restrict_total,← total_plus]
  apply total_le
  intro b _
  rw [hj b,hk b,hi b,hy b]
  have e := pairs_shrink b i
  have f := pairs_shrink b j
  cases h : axis b i <;> cases g : axis b j <;> cases l : axis b k <;>
    simp [h,g,Side.hit,isPair] at e f ⊢ <;> grind

end Ternary.Spruce
