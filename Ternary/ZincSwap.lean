import Ternary.ZincFlow

/-! Conservation of the transverse difference between two columns. -/
namespace Ternary.Zinc
open Lower Chart Joint Wren Yarrow
set_option maxHeartbeats 4800000
set_option maxRecDepth 4096

def Five (s i j k l : Fin 5) : Prop :=
  s ≠ i ∧ s ≠ j ∧ s ≠ k ∧ s ≠ l ∧ i ≠ j ∧ i ≠ k ∧ i ≠ l ∧
  j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ ∀ t, t=s ∨ t=i ∨ t=j ∨ t=k ∨ t=l

variable {s i j k l : Fin 5}

theorem complete (si : s ≠ i) (sj : s ≠ j) (ij : i ≠ j) :
    ∃ k l, Five s i j k l := by
  have g : ∀ s i j : Fin 5, s ≠ i → s ≠ j → i ≠ j →
      ∃ k l, s ≠ i ∧ s ≠ j ∧ s ≠ k ∧ s ≠ l ∧ i ≠ j ∧ i ≠ k ∧ i ≠ l ∧
        j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ ∀ t, t=s ∨ t=i ∨ t=j ∨ t=k ∨ t=l := by decide +kernel
  exact g _ _ _ si sj ij

theorem five_sum (f : Five s i j k l) (g : Fin 5 → Nat) :
    sumI g = g s + g i + g j + g k + g l := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,all⟩ := f
  have h : g = fun t => g s*(if t=s then 1 else 0) + g i*(if t=i then 1 else 0) +
      g j*(if t=j then 1 else 0) + g k*(if t=k then 1 else 0) +
      g l*(if t=l then 1 else 0) := by
    funext t
    rcases all t with rfl|rfl|rfl|rfl|rfl <;> grind
  have := congrArg sumI h
  simpa only [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] using this

theorem remaining (f : Five s i j k l) :
    ∃ s' j' k' l' : Fin 4, Keeps i s s' ∧ Keeps i j j' ∧ Keeps i k k' ∧
      Keeps i l l' ∧ Frame j' s' k' l' := by
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,_⟩ := f
  obtain ⟨s',hs⟩ := keep i s (Ne.symm si)
  obtain ⟨j',hj⟩ := keep i j ij
  obtain ⟨k',hk⟩ := keep i k ik
  obtain ⟨l',hl⟩ := keep i l il
  have full : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∀ t, t=a ∨ t=b ∨ t=c ∨ t=d := by decide +kernel
  have js' : j' ≠ s' := separate (i:=i) hj hs (Ne.symm sj)
  have jk' : j' ≠ k' := separate (i:=i) hj hk jk
  have jl' : j' ≠ l' := separate (i:=i) hj hl jl
  have sk' : s' ≠ k' := separate (i:=i) hs hk sk
  have sl' : s' ≠ l' := separate (i:=i) hs hl sl
  have kl' : k' ≠ l' := separate (i:=i) hk hl kl
  exact ⟨s',j',k',l',hs,hj,hk,hl,js',jk',jl',sk',sl',kl',
    full _ _ _ _ js' jk' jl' sk' sl' kl'⟩

theorem exchange (L : List (Box 5)) (f : Five s i j k l) :
    cell L i j k + Xij L i k + bar L s k + 2*Xij L s k + width2 L l + 3*deg L l =
    cell L i j l + Xij L i l + bar L s l + 2*Xij L s l + width2 L k + 3*deg L k := by
  have g := five_sum f
  obtain ⟨_,_,sk,sl,_,ik,il,_⟩ := f
  simp only [width2,per_axis,cell,bar,deg,deg2,Xij,sk,sl,ik,il,ite_false,
    ← total_scale,← total_plus]
  apply congrArg (total L)
  funext b
  have e := g (fun t => isPair (axis b t))
  rw [sumI_pairs] at e
  have ek : pairs (shrink b k) = pairs b - isPair (axis b k) := by
    rw [pairs_shrink b k,Nat.add_sub_cancel]
  have el : pairs (shrink b l) = pairs b - isPair (axis b l) := by
    rw [pairs_shrink b l,Nat.add_sub_cancel]
  rw [ek,el,e]
  cases axis b s <;> cases axis b i <;> cases axis b j <;> cases axis b k <;>
    cases axis b l <;> rfl

end Ternary.Zinc
