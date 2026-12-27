# Bicirculantes e potências de primo: certificado integral em Lean

Este suplemento substitui o **estado parcial de formalização** descrito nas versões anteriores da nota. O resultado matemático é o mesmo. O comprimento n de cada órbita é a potência de primo; a ordem do grafo é 2n.

## Declarações principais

- `BiGraph.ordinary_prime_power_iff` (prova/PaperOrbit.lean): dados p primo, n=p^(e+1)≥3 e um grafo simples, conexo e 4-regular cujo automorfismo possui duas órbitas disjuntas, exaustivas e ambas de período mínimo n, existe rotulagem distance magic se e somente se o grafo é isomorfo a W(n).
- `BiGraph.ordinary_self_reverse`: nos casos positivos, existe uma rotulagem em que a troca de rótulos complementares é um automorfismo.
- `BiGraph.rose_window_parameters` (prova/Rose.lean): para a apresentação R_n(a,r), o critério é r=±1 e a=±2 nos resíduos módulo n, sob simplicidade/tetravalência na apresentação (a≠0 e 2r≠0).

A formalização não postula a forma de W(n) como hipótese; tampouco assume existência de coordenadas, divisibilidade espectral, forma de raios ou uma classificação de grafos. A rotação por um passo é obtida do próprio automorfismo e dos dois períodos em OrdinaryOrbits.lean. O código geral não faz uso da enumeração numérica de exemplos da nota anterior.

## Organização

1. `Bicirculants.lean`: rotulagem bijetiva com rótulos naturais 1…2n e soma constante dos quatro vizinhos distintos, isomorfismos, construção positiva.
2. `OrdinaryOrbits.lean`, `OrbitPresentation.lean`, `Presentation.lean`: parametrização deduzida dos vértices e arestas; separação pelos graus internos d=0,1,2,3.
3. `Spectral.lean`, `Cyclic.lean`: irreducibilidade e periodicidade ciclotômicas e conversão das somas de vizinhos em equações de convolução. São usadas divisibilidades de polinômios sobre os racionais. Não há aproximação numérica na prova.
4. Ramos: dois raios (TwoSpokes, OddSpokes, EvenSpokes, LiteralTwo e Structure); três raios (OneInternal, LiteralOne); um raio (ThreeInternal, LiteralThree); quatro raios (OddBipartite, FourSpokesEven, FourLiteral, FourIso e FourCombined).
5. `Cases.lean`, `Classification.lean`, `PaperOrbit.lean`: esgotamento dos graus e transporte da propriedade ao grafo original.
6. `inventory.json` e `prova/modules.txt`: lista de todas as 27 fontes locais da prova e hashes individuais; `prova/Verify.lean`: enunciados e inspeção dos axiomas. Metadados e relatório de segunda compilação no diretório de auditoria.

## Como verificar

Pré-requisitos: Python 3, Lean/Lake 4.12.0 (commit dc2533473114), Mathlib4 v4.12.0. Em computador próprio, com rede disponível somente para a instalação das dependências:

```sh
git clone --depth 1 --branch v4.12.0 https://github.com/leanprover-community/mathlib4.git
cd mathlib4
lake exe cache get Mathlib/RingTheory/Polynomial/Cyclotomic/Roots.lean Mathlib/Data/ZMod/Basic.lean
lake env python3 /caminho/absoluto/ao/pacote/prova/rebuild.py
```

O script verifica os hashes, cria um diretório vazio, compila todos os arquivos locais do zero e só aceita saída de sucesso. Não usa arquivos .olean pré-existentes do projeto. Importa as dependências públicas da versão especificada do Lean/Mathlib, como qualquer prova dependente dessa biblioteca. Os avisos de estilo de táticas não são provas omitidas.

Para conferir manualmente, após configurar `lakefile.lean` em prova/: `lake update`, `lake build`, `lake env lean Verify.lean`. A versão do Mathlib está fixada na tag v4.12.0; o manifesto de dependências dessa versão é fornecido separadamente.

## Alcance

Este certificado não resolve a classificação para todos os comprimentos de órbita, nem o problema para a família (iii) da seção 5.3 de Rozman. O Lean verifica a declaração formal; a correspondência com a motivação, a novidade e a publicação devem passar por revisão humana independente.

Fontes: [Miklavič e Šparl 2021, Problema 5.4](https://doi.org/10.1016/j.disc.2021.112557), [Rozman, Problema 5.14](https://arxiv.org/html/2612.00348v1#S5), [Mathlib v4.12.0](https://github.com/leanprover-community/mathlib4/tree/v4.12.0).

## Auditoria independente

Uma segunda compilação em diretório limpo verificou os mesmos 27 hashes e os três enunciados finais. O log completo (com avisos de estilo) e o recibo JSON ficam em `auditoria/`. Esta é uma revisão de agentes, não revisão humana por pares. O artigo em `nota/` apenas atualiza a verificação do texto anterior.
