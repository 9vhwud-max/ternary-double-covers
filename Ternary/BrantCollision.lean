import Ternary.BrantCover

namespace Ternary.Brant
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover
open Heron Pine
open Auk

/-! Every pair of distinct openings requires a local exception at its target. -/

section
variable {i j k l : Fin d} {v : Window d}

theorem Route.spread (u : Route i k c v) (mi : i∈I) (mk : k∈I) : shares I c v :=
  fun r hr => u.outside r (fun e => hr (e ▸ mi)) (fun e => hr (e ▸ mk))

theorem owing (p : Route i k c v) {r : Fin d} (hr : tick L v r=1)
    (mi : i∈r::I) (mk : k∈r::I) (sub : J ⊆ r::I) (bad : ¬Clean L J c r) :
    1 ≤ reach i k (bill L I r) c := by
  have e := close_bill hr (p.spread mi mk).symm sub bad
  have hp := p.pays (bill L I r)
  rwa [e] at hp

theorem collide (h : Double L) (p : Cert L c i j k) (q : Cert L c i j l) (ne : k≠l) :
    1 ≤ rain L j k l c +
      reach i k (bill L [i,k,l] j) c + reach i k (bill L [i,j,l] k) c +
      reach i l (bill L [i,j,k] l) c := by
  by_cases e : rain L j k l c=0
  · have bad := obstruct h p.jk q.jk ne p.spoke.2.2 q.spoke.2.2
    obtain ⟨x,rx,hx,hk⟩ := p.source
    obtain ⟨y,ry,_,hl⟩ := q.source
    by_cases a : Clean L [j,k,l] c j
    · by_cases b : Clean L [j,k,l] c k
      · by_cases t : Clean L [j,k,l] c l
        · exfalso; apply bad; refine ⟨?_,light_of_dry h e⟩
          intro n hn
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
          rcases hn with rfl|rfl|rfl <;> assumption
        have := owing (I:=[i,j,k]) ry hl (by simp) (by simp)
          (by intro n hn; simp at hn ⊢; grind) t
        omega
      have := owing (I:=[i,j,l]) rx hk (by simp) (by simp)
        (by intro n hn; simp at hn ⊢; grind) b
      omega
    have := owing (I:=[i,k,l]) rx hx (by simp) (by simp)
      (by intro n hn; simp at hn ⊢; grind) a
    omega
  omega

noncomputable def diag (L : List (Box d)) (i k l : Fin d) (v : Window d) :=
  (if l=k then 1 else 0) * busy L [i] v

theorem collision (h : Double L) (i j k l : Fin d) (v : Window d) :
    ticket L i j k v * ticket L i j l v ≤ diag L i k l v + rain L j k l v +
      reach i k (bill L [i,k,l] j) v + reach i k (bill L [i,j,l] k) v +
      reach i l (bill L [i,j,k] l) v := by
  unfold ticket
  by_cases p : Cert L v i j k
  · by_cases q : Cert L v i j l
    · rw [yes p,yes q,Nat.one_mul]
      by_cases e : k=l
      · subst l; rw [diag,ite_eq_left rfl,cert_near p]; omega
      have := collide h p q e; omega
    rw [no q,Nat.mul_zero]; exact Nat.zero_le _
  rw [no p,Nat.zero_mul]; exact Nat.zero_le _
end

end Ternary.Brant
