import Quartic75.Late.LLData

/-! # A longer chord ending before the second coordinate turn -/
namespace DeepChord
noncomputable section
export LateChord (Q K tau r h x y J z k sec V D U W F arc Q' K' T' omega B num R
  corrected wall N tau_pos J_pos qr)
set_option autoImplicit false

structure Good (l : ℝ) : Prop where
  contacts : Center75.Nominal.Contacts (h l) (x false l) (x true l)
  left : -117/1000 < x false l ∧ x false l < -105/1000
  right : 537/1000 < x true l ∧ x true l < 541/1000
  rightK : 4/10 < K (x true l) ∧ K (x true l) < 615/1000
  scale : tau l < 3/100
  turn : 92/100 < r l ∧ r l < 93/100
  lower : 2/1000 < y false l
  order : y false l < y true l
  upper : y true l < 55/100
  small : 1/10^115 < tau l ∧ tau l < 2/10^115

structure Inside (l s : ℝ) : Prop where
  turn : 92/100 < r l ∧ r l < 93/100
  scale : tau l < 3/100
  range : |s| < 55/100
  kval : k l s < 616/1000

end
end DeepChord
