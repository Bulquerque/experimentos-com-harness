# Sete certificados Lean: revisão de 28/12/2026



Todos os sete casos foram recompilados em diretórios novos, Lean 4.12.0 (dc2533473114); 86 arquivos-fonte e 18 declarações verificadas. Apenas propext, Classical.choice e Quot.sound (ou nenhuma dependência). Nenhum axioma adicional. O caso Rose usou Mathlib v4.12.0 com 1.689 módulos transitivos do cache oficial.



Acervo já publicado no GitHub: https://github.com/Bulquerque/experimentos-com-harness/tree/main/matematica . Esta revisão não foi submetida nem promoveu alterações públicas ao repositório.



A verificação formal demonstra os enunciados escritos no Lean. A correspondência com o enunciado do artigo e a prioridade científica exigem revisão humana. Em especial, uma publicação de terceiro pode conter resultado equivalente e cada enunciado deve ser comparado com sua fonte primária. Não usar “conjectura resolvida” fora do escopo exato.



## Resultados e limites



## 01_london

Fonte original: https://arxiv.org/html/2605.26695v1#S7

Conjecturas 7.2 e 7.5 para toda clique de tamanho k≥3; K₅ em até 11 rodadas, sem otimalidade.

Limites: Só o enunciado indicado; prioridade científica não comprovada.

Declarações: London.conjecture_7_2, London.conjecture_7_5, London.milestone_five.

Recompilação: êxito; 4 módulos, 3 declarações, 2.25 s.


## 02_supertokens

Fonte original: https://arxiv.org/html/2611.06275v1#S4.SS4

Diâmetro exato 2n−1 para quatro fichas distintas, capacidade dois e ciclo ímpar n≥3; não toda a Conjectura 4.5.

Limites: Só o enunciado indicado; prioridade científica não comprovada.

Declarações: Supertokens.diameter_bound_iff, Supertokens.paper_diameter.

Recompilação: êxito; 11 módulos, 2 declarações, 39.25 s.


## 03_riis

Fonte original: https://arxiv.org/html/2612.33153v1#S2

Existência de um ciclo estrito de cinco palavras de comprimento máximo 11, com perfis distintos.

Limites: Igualdade L(5)=11 usa o limite inferior computacional de Riis (§2), não formalizado aqui.

Declarações: Coin.riis_five_at_most_eleven.

Recompilação: êxito; 14 módulos, 1 declarações, 54.54 s.


## 04_wagner

Fonte original: https://ajc.maths.uq.edu.au/pdf/95/ajc_v95_p459.pdf#page=7

Existência da obstrução: grafo simples subcúbico, todo grau 3 em triângulo ou quadrado, sem coloração (1,2,2,2,2).

Limites: Minimalidade tem prova escrita; classificação das duas obstruções de ordem oito tem censo independente, não Lean.

Declarações: Wagner.negative_answer, Wagner.not_pack.

Recompilação: êxito; 1 módulos, 2 declarações, 27.02 s.


## 05_packing

Fonte original: https://arxiv.org/html/2603.25113v1#S5

Todo grafo simples finito 0-saturado, subcúbico e com cada cúbico em triângulo ou quadrado admite (1,2,3,4); seis vértices mostram que quatro podem ser necessárias.

Limites: Conjectura 1 do arXiv:2603.25113, não a primeira pergunta do outro artigo de El Zein e Mortada refutada por Wagner.

Declarações: ElZeinMortada.packing_four, ElZeinMortada.conjecture_1, ElZeinMortada.optimality.

Recompilação: êxito; 20 módulos, 3 declarações, 22.52 s.


## 06_rose

Fonte original: https://arxiv.org/html/2612.00348v1#S5

Bicirculante simples conexo 4-regular, com duas órbitas de tamanho n, uma potência de primo ≥3: é distance magic se e somente se é W(n); os casos positivos admitem rotulação autoinversa.

Limites: Não resolve todos os tamanhos nem a família (iii) de Rozman.

Declarações: BiGraph.ordinary_prime_power_iff, BiGraph.ordinary_self_reverse, BiGraph.rose_window_parameters.

Recompilação: êxito; 27 módulos, 3 declarações, 109.99 s.


## 07_miyadera

Fonte original: https://arxiv.org/html/2612.00079v1#S8

Todo comprimento ímpar n≥9: no gabarito com um V a mais e sem três iguais consecutivos, a estratégia ótima única é F na terceira e antepenúltima e V nas demais.

Limites: Certificado por recorrência inteira, sem Fourier ou Arb. Não abrange pesos arbitrários da Conjectura 8.1.

Declarações: M.sign_all, M.words_nodup, M.literal_total, M.teacher_unique.

Recompilação: êxito; 9 módulos, 4 declarações, 50.29 s.


## Checklist para submissão

1. Ler a formulação original e validar a tradução formal, hipótese por hipótese.

2. Verificar trabalhos posteriores, versões e resultados equivalentes; Wagner: a propriedade do grafo já consta de literatura anterior, a contribuição deve ser descrita como resposta à questão.

3. Distinguir a prova formal, a prova escrita e as alegações de prioridade. Não atribuir o limite inferior de Riis ao nosso código.

4. Conferir autoria, declarar assistência de IA de acordo com a política do periódico, licenças e reprodutibilidade.

5. Obter revisão matemática humana independente antes de arXiv ou submissão.
